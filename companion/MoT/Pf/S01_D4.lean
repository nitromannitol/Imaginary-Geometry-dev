import MoT.Pf.S01_D2
import MoT.Pf.S01_D3
import MoT.Pf.S01_M10

/-!
# Theorem 1.3 for a good pair

The mating relation is carried to the sphere by the map which collapses the boundary of the rectangle
to one point. There it is closed, its classes are connected and do not separate, so that Moore's
quotient theorem applies. Each point of the rectangle is joined to an end of a vertical.
-/

open Set Function Topology MoT.Top MoT.Top.Moore MoT.Pf.S01_D1

namespace MoT.Pf.S01_D4

/-- **Proposition 1.1**, the direction from the classes to the sphere. -/
theorem isTopSphere_quotient (r : Setoid S2) (hclosed : IsClosed {p : S2 × S2 | r p.1 p.2})
    (hconn : ∀ a, IsConnected {b | r a b}) (hcompl : ∀ a, IsConnected {b | r a b}ᶜ) :
    IsTopSphere (Quotient r) := by
  have hs : ∀ a : S2, {b | (⊥ : Setoid S2) a b} = {a} := fun a => by
    ext b
    exact ⟨fun h => (Eq.symm h : b = a), fun h => (Eq.symm h : a = b)⟩
  have h₀ : SphereLike (Quotient (⊥ : Setoid S2)) :=
    MoT.Pf.S01_M1.sphereLike_quotient ⊥ isClosed_diagonal (fun a => hs a ▸ isConnected_singleton)
      (fun a => hs a ▸ MoT.Pf.S01_M1.isConnected_compl_point a)
  let e : S2 ≃ₜ Quotient (⊥ : Setoid S2) :=
    { toFun := Quotient.mk ⊥
      invFun := Quotient.lift id fun _ _ h => h
      left_inv := fun _ => rfl
      right_inv := fun z => by
        obtain ⟨w, rfl⟩ := Quotient.mk_surjective z
        rfl
      continuous_toFun := continuous_quotient_mk'
      continuous_invFun := continuous_id.quotient_lift _ }
  obtain ⟨f⟩ := MoT.Pf.S01_M10.SphereLike.homeomorph
    (MoT.Pf.S01_M1.sphereLike_quotient r hclosed hconn hcompl) h₀
  exact ⟨f.trans e.symm⟩

/-- The last time at which a path is at a level below its present value. -/
theorem exists_last {g : ℝ → ℝ} {t k : ℝ} (ht : 0 ≤ t) (hg : ContinuousOn g (Icc 0 t))
    (h0 : g 0 ≤ k) (hk : k < g t) : ∃ s ∈ Icc 0 t, g s = k ∧ ∀ u ∈ Icc s t, k ≤ g u := by
  set S := Icc 0 t ∩ g ⁻¹' Iic k with hS
  have hScl : IsClosed S := hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hSbdd : BddAbove S := bddAbove_Icc.mono inter_subset_left
  have hs : sSup S ∈ S := hScl.csSup_mem ⟨0, left_mem_Icc.2 ht, h0⟩ hSbdd
  have hst : sSup S < t := lt_of_le_of_ne hs.1.2 fun e => hk.not_ge (e ▸ hs.2)
  have above : ∀ u ∈ Ioc (sSup S) t, k < g u := fun u hu => not_le.1 fun hle =>
    hu.1.not_ge (le_csSup hSbdd ⟨⟨hs.1.1.trans hu.1.le, hu.2⟩, hle⟩)
  have hge : k ≤ g (sSup S) := by
    have hcont : ContinuousWithinAt g (Ioc (sSup S) t) (sSup S) :=
      (hg _ hs.1).mono fun u hu => ⟨hs.1.1.trans hu.1.le, hu.2⟩
    have : (𝓝[Ioc (sSup S) t] sSup S).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioc hst.ne]
      exact left_mem_Icc.2 hst.le
    exact ge_of_tendsto hcont (eventually_nhdsWithin_of_forall fun u hu => (above u hu).le)
  refine ⟨sSup S, hs.1, le_antisymm hs.2 hge, fun u hu => ?_⟩
  rcases eq_or_lt_of_le hu.1 with e | hlt
  · exact e ▸ hge
  · exact (above u ⟨hlt, hu.2⟩).le

/-- **D4.** The conclusion of Theorem 1.3 for a good pair (from D1, D2, D3 and Proposition 1.1). -/
theorem GoodPair.theorem_1_3 {T : ℝ} {x y : ℝ → ℝ} {C : ℝ} (h : GoodPair T x y)
    (hC : ∀ t ∈ Icc 0 T, x t + y t < C) :
    IsClosed {p : Rect T C × Rect T C | matingSetoid T x y C p.1 p.2} ∧
      IsTopSphere (Mating T x y C) ∧
      ∃ φ : Icc 0 T → Mating T x y C, Continuous φ ∧ Function.Surjective φ ∧
        ∀ t : Icc 0 T, ∃ (h₁ : (t.1, x t) ∈ Rect T C) (h₂ : (t.1, C - y t) ∈ Rect T C),
          φ t = Quotient.mk _ ⟨_, h₁⟩ ∧ φ t = Quotient.mk _ ⟨_, h₂⟩ := by
  have hrel := MoT.Pf.S01_D1.GoodPair.isClosed_rel h hC
  have h0T : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 h.pos.le
  have hC0 : 0 < C := by
    have := hC 0 h0T
    rwa [h.x0, h.y0, add_zero] at this
  have : CompactSpace (Rect T C) :=
    isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
  -- carry the relation to the sphere
  obtain ⟨f, hf, hs, hff⟩ := MoT.Pf.S01_D2.exists_collapse h.pos hC0
  have hfib : ∀ p q, f p = f q → matingSetoid T x y C p q := by
    intro p q e
    rcases (hff p q).1 e with rfl | hb
    · exact (matingSetoid T x y C).refl' p
    · exact (MoT.Pf.S01_D1.GoodPair.rel_iff h hC p q).2 (Or.inl hb)
  set g := surjInv hs with hg
  set r : Setoid S2 := (matingSetoid T x y C).comap g with hr
  have hgf : ∀ p, matingSetoid T x y C (g (f p)) p := fun p => hfib _ _ (surjInv_eq hs (f p))
  have hrf : ∀ p q, r (f p) (f q) ↔ matingSetoid T x y C p q := fun p q =>
    ⟨fun c => (matingSetoid T x y C).trans' ((matingSetoid T x y C).symm' (hgf p))
        ((matingSetoid T x y C).trans' c (hgf q)),
      fun c => (matingSetoid T x y C).trans' (hgf p)
        ((matingSetoid T x y C).trans' c ((matingSetoid T x y C).symm' (hgf q)))⟩
  have hcls : ∀ p, {b | r (f p) b} = f '' {q | matingSetoid T x y C p q} := by
    intro p
    ext b
    obtain ⟨q, rfl⟩ := hs b
    constructor
    · exact fun c => ⟨q, (hrf p q).1 c, rfl⟩
    · rintro ⟨q', c, e⟩
      show r (f p) (f q)
      rw [← e]
      exact (hrf p q').2 c
  have hrclosed : IsClosed {p : S2 × S2 | r p.1 p.2} := by
    have e : {p : S2 × S2 | r p.1 p.2} =
        Prod.map f f '' {p : Rect T C × Rect T C | matingSetoid T x y C p.1 p.2} := by
      ext ⟨a, b⟩
      obtain ⟨p, rfl⟩ := hs a
      obtain ⟨q, rfl⟩ := hs b
      constructor
      · exact fun c => ⟨(p, q), (hrf p q).1 c, rfl⟩
      · rintro ⟨⟨p', q'⟩, c, e⟩
        show r (f p) (f q)
        have e1 : f p' = f p := congrArg Prod.fst e
        have e2 : f q' = f q := congrArg Prod.snd e
        rw [← e1, ← e2]
        exact (hrf p' q').2 c
    rw [e]
    exact (hrel.isCompact.image (hf.prodMap hf)).isClosed
  have cls : ∀ a, IsConnected {b | r a b} ∧ IsConnected {b | r a b}ᶜ := by
    intro a
    obtain ⟨p, rfl⟩ := hs a
    rw [hcls p]
    exact MoT.Pf.S01_D3.GoodPair.classes h hC hf hs hff p
  have hsph := isTopSphere_quotient r hrclosed (fun a => (cls a).1) fun a => (cls a).2
  -- the two quotients are the same
  have htop : IsTopSphere (Mating T x y C) := by
    obtain ⟨e⟩ := hsph
    have : T2Space (Quotient r) := e.symm.t2Space
    let F : Mating T x y C → Quotient r :=
      Quotient.lift (fun p => Quotient.mk r (f p)) fun p q c => Quotient.sound ((hrf p q).2 c)
    have hF : Continuous F := (continuous_quotient_mk'.comp hf).quotient_lift _
    have hb : Bijective F := by
      constructor
      · intro a b
        induction a using Quotient.inductionOn with | _ p =>
        induction b using Quotient.inductionOn with | _ q =>
        exact fun c => Quotient.sound ((hrf p q).1 (Quotient.exact c))
      · intro z
        obtain ⟨a, rfl⟩ := Quotient.mk_surjective z
        obtain ⟨p, rfl⟩ := hs a
        exact ⟨Quotient.mk _ p, rfl⟩
    exact ⟨(Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hb) hF).trans e⟩
  refine ⟨hrel, htop, ?_⟩
  -- the space-filling path
  have hmem : ∀ t ∈ Icc 0 T, (t, x t) ∈ Rect T C ∧ (t, C - y t) ∈ Rect T C ∧
      (t, x t) ∈ vert x y C t ∧ (t, C - y t) ∈ vert x y C t := by
    intro t ht
    have hx := x_nonneg h ht
    have hy := y_nonneg h ht
    have hlt := hC t ht
    exact ⟨⟨ht, hx, show x t ≤ C by linarith⟩,
      ⟨ht, show 0 ≤ C - y t by linarith, show C - y t ≤ C by linarith⟩,
      ⟨rfl, le_rfl, show x t ≤ C - y t by linarith⟩,
      ⟨rfl, show x t ≤ C - y t by linarith, le_rfl⟩⟩
  have hvert : ∀ t ∈ Icc 0 T, ∀ a b : Rect T C, a.1 ∈ vert x y C t → b.1 ∈ vert x y C t →
      matingSetoid T x y C a b := fun t ht a b ha hb => .rel _ _ (Or.inl ⟨t, ht, ha, hb⟩)
  set φ : Icc 0 T → Mating T x y C := fun t => Quotient.mk _ ⟨(t.1, x t), (hmem _ t.2).1⟩ with hφ
  have hφc : Continuous φ := by
    refine continuous_quotient_mk'.comp (Continuous.subtype_mk ?_ _)
    exact continuous_subtype_val.prodMk h.contx.domRestrict
  refine ⟨φ, hφc, fun z => ?_, fun t => ⟨(hmem _ t.2).1, (hmem _ t.2).2.1, rfl, ?_⟩⟩
  swap
  · exact Quotient.sound (hvert t.1 t.2 _ _ (hmem _ t.2).2.2.1 (hmem _ t.2).2.2.2)
  obtain ⟨p, rfl⟩ := Quotient.mk_surjective z
  have hp1 : p.1.1 ∈ Icc 0 T := p.2.1
  have hsubI : Icc 0 p.1.1 ⊆ Icc 0 T := Icc_subset_Icc_right hp1.2
  have fin : ∀ s (hs : s ∈ Icc 0 T), matingSetoid T x y C ⟨(s, x s), (hmem s hs).1⟩ p →
      ∃ t, φ t = Quotient.mk _ p := fun s hs c => ⟨⟨s, hs⟩, Quotient.sound c⟩
  by_cases hlow : p.1.2 < x p.1.1
  · obtain ⟨s, hsI, he, hge⟩ := exists_last (k := p.1.2) hp1.1 (h.contx.mono hsubI)
      (by rw [h.x0]; exact p.2.2.1) hlow
    have hsT := hsubI hsI
    refine fin s hsT (.rel _ _ (Or.inr ⟨s, p.1.1, p.1.2, Or.inl ⟨hsT.1, hsI.2, hp1.2, p.2.2.1, hge⟩,
      ⟨left_mem_Icc.2 hsI.2, he⟩, ⟨right_mem_Icc.2 hsI.2, rfl⟩⟩))
  by_cases hup : C - y p.1.1 < p.1.2
  · obtain ⟨s, hsI, he, hge⟩ := exists_last (g := fun u => y u - C) (k := -p.1.2) hp1.1
      ((h.conty.mono hsubI).sub continuousOn_const)
      (by have := p.2.2.2; rw [h.y0]; linarith) (by linarith)
    have hsT := hsubI hsI
    have hseg' : matingSetoid T x y C ⟨(s, C - y s), (hmem s hsT).2.1⟩ p := by
      refine .rel _ _ (Or.inr ⟨s, p.1.1, p.1.2, Or.inr ⟨hsT.1, hsI.2, hp1.2, p.2.2.2,
        fun u hu => ?_⟩, ⟨left_mem_Icc.2 hsI.2, ?_⟩, ⟨right_mem_Icc.2 hsI.2, rfl⟩⟩)
      · have := hge u hu
        linarith
      · show C - y s = p.1.2
        linarith
    exact fin s hsT ((matingSetoid T x y C).trans'
      (hvert s hsT _ _ (hmem s hsT).2.2.1 (hmem s hsT).2.2.2) hseg')
  · exact fin _ hp1 (hvert _ hp1 _ p (hmem _ hp1).2.2.1 ⟨rfl, not_lt.1 hlow, not_lt.1 hup⟩)

end MoT.Pf.S01_D4
