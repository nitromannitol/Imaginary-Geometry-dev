import MoT.S12E1E
import MoT.S13R1H
import MoT.S13S1D
import MoT.S13MF

/-!
# 13.M, part I: other lists of the same pieces

* `Reg.full`, `Reg.fin`: a regular chain has diffuse, full, finite lengths on both banks.
* `at_indep`: two lists of the same pieces have the same readings, if the pieces are regular.
* `renest`: if `f` is another list of the pieces of the inner chain, there is a list `d` of the sector of the ambient chain which corresponds to `f`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped ENNReal Classical

namespace MoT.S13M

open MoT.Anc MoT.Sk13 MoT.S13C0
open IGBlueprint.Lib.N5_3Fin (Good)

variable {γ : ℝ} {p q : RawChain (Dec hWin 1)} {σ τ s : Side}

theorem Reg.full {r : RawChain HField} (hr : RegChain γ r) (s : Side) : Full γ r s := fun m l g hg => by
  have h := (hr.length m l g hg).1.diffuse
  refine ⟨fun x => ?_, fun B hB hB' hne => ?_⟩
  · by_cases hx : 0 < x
    · rw [S13O.bankLen_apply γ g s (singleton_subset_iff.2 hx) (measurableSet_singleton x), image_singleton]; exact h.1 _
    · unfold bankLen
      rw [Measure.restrict_apply (measurableSet_singleton x), show ({x} : Set ℝ) ∩ Ioi 0 = ∅ from by ext y; simp; rintro rfl; exact not_lt.1 hx,
        measure_empty]
  · rw [S13O.bankLen_apply γ g s hB hB'.measurableSet]
    refine h.2 _ ((S13O.image_subset s hB).trans (S13O.ray_subset s)) ?_ (hne.image _)
    rw [S13O.image_sign]; exact hB'.preimage (continuous_const.mul continuous_id)

theorem Reg.fin {r : RawChain HField} (hr : RegChain γ r) (s : Side) : FinPos γ r s := fun m x hm _ => by
  obtain ⟨⟨l, g⟩, hg⟩ := Option.isSome_iff_exists.1 hm
  rw [pos_eq, show fieldAt r m = g by simp [fieldAt, hg]]
  exact ENNReal.add_lt_top.2 ⟨hr.prefix_length m s hm, (hr.length m l g hg).2 s x⟩

theorem not_pole : pole ∉ half := S13C1.pole_notMem_half

theorem Lists.reg {d d' : CutData} (hG : Chords p) (hd : Lists γ p σ d) (hd' : Lists γ p σ d') (hr : RegChain γ d'.out) : RegChain γ d.out := by
  refine S13R1.reg_congr (list_unique (fun _ h => h) (fun i l h c e => ?_) hd hd') hr
  have hc := hG i l h c e
  exact goodWalls_chord hc.1 (S13C1.outwards hc) _

/-- The entry of another list with the same piece; the charts differ by a dilation. -/
theorem Lists.match {d d' : CutData} (hG : Chords p) (hd : Lists γ p σ d) (hd' : Lists γ p σ d') {m : ℕ} (hm : (d.out m).isSome) :
    ∃ (m' : ℕ) (a : ℝ), (d'.out m').isSome ∧ 0 < a ∧ d'.idx m' = d.idx m ∧ (d'.piece m').U = (d.piece m).U ∧
      (∀ z ∈ H, (d.piece m).F (pt z) = (d'.piece m').F (pt (a * z))) ∧ (∀ t : ℝ, (d.piece m).F (realPt t) = (d'.piece m').F (realPt (a * t))) ∧
      (∀ s, ∀ x > 0, (d.piece m).u s x = (d'.piece m').u s (a * x)) ∧ (d.piece m).a = (d'.piece m').a ∧ (d.piece m).b = (d'.piece m').b ∧
      (d.piece m).F pole = (d'.piece m').F pole ∧ fieldAt d.out m = S13R1.dl γ a (fieldAt d'.out m') := by
  obtain ⟨l, h, c, e, hp, hg⟩ := hd.entry hm
  obtain ⟨m', hm', hi, hU⟩ := hd'.2.2.1 _ _ _ _ e _ (by rw [← fin_one c]; exact hp)
  obtain ⟨l', h', c', e', hp', hg'⟩ := hd'.entry hm'
  rw [hi, e] at e'
  obtain ⟨rfl, rfl, rfl⟩ : l = l' ∧ h = h' ∧ c = c' := by simpa using e'
  have hc := hG _ _ _ _ e
  obtain ⟨a, ha, h1, h2, h3, h4, h5⟩ := determined (goodWalls_chord (c := fun _ => c 0) hc.1 (S13C1.outwards hc) _) hp hp' hU.symm not_pole
  refine ⟨m', a, hm', ha, hi, hU, h1, h2, h3, h4, h5, ?_, ?_⟩
  · rw [(hp.2 .left).1.2.2, (hp'.2 .left).1.2.2, h5]
  · rw [hg, hg']
    unfold S13R1.dl
    rw [chg_comp γ (S13S1.conf_piece hp') (conf_mul_half ha)]
    exact chg_congr h fun z hz => congrArg value (h1 z hz)

/-- **The readings do not depend on the list**, if the pieces are regular. -/
theorem at_indep {d d' : CutData} (hG : Chords p) (hd : Lists γ p σ d) (hd' : Lists γ p σ d') (hr : RegChain γ d'.out) {i : ℕ} {t : ℝ} {v : ℝ≥0∞}
    (h : At γ d τ i t v) : At γ d' τ i t v := by
  obtain ⟨m, x, hm, hx, rfl, rfl, rfl⟩ := h
  choose f κ g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 using fun m : S13R3.Ent d.out => hd.match hG hd' m.2
  choose f' κ' k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 using fun m : S13R3.Ent d'.out => hd'.match hG hd m.2
  let E : S13R3.Ent d.out ≃ S13R3.Ent d'.out :=
    { toFun := fun m => ⟨f m, g1 m⟩
      invFun := fun m => ⟨f' m, k1 m⟩
      left_inv := fun m => Subtype.ext (hd.2.1 _ _ (k1 _) m.2 ((k3 _).trans (g3 m)) ((k4 _).trans (g4 m)))
      right_inv := fun m => Subtype.ext (hd'.2.1 _ _ (g1 _) m.2 ((g3 _).trans (k3 m)) ((g4 _).trans (k4 m))) }
  have hlab : ∀ m m' : S13R3.Ent d.out, lab d.out m < lab d.out m' ↔ lab d'.out (E m) < lab d'.out (E m') := fun m m' => by
    rw [hd.2.2.2 _ _ m.2 m'.2, hd'.2.2.2 _ _ (E m).2 (E m').2]
    show _ ↔ lab p (d'.idx (f m)) < lab p (d'.idx (f m')) ∨ (d'.idx (f m) = d'.idx (f m') ∧ (d'.piece (f m)).a .left < (d'.piece (f m')).a .left)
    rw [g3, g3, g8, g8]
  have hL : ∀ m' : S13R3.Ent d'.out, LengthReadings γ (fieldAt d'.out m') := fun m' => by
    obtain ⟨⟨l, k⟩, hk⟩ := Option.isSome_iff_exists.1 m'.2
    rw [show fieldAt d'.out m' = k by simp [fieldAt, hk]]
    exact (hr.length _ _ _ hk).1
  have hT : ∀ m : S13R3.Ent d.out, bankTotal γ (fieldAt d.out m) τ = bankTotal γ (fieldAt d'.out (E m)) τ := fun m => by
    rw [g11 m]; exact S13R3.bank_dil (hL (E m)) (g2 m) τ
  refine ⟨f ⟨m, hm⟩, κ ⟨m, hm⟩ * x, g1 _, mul_pos (g2 _) hx, g3 _, (g7 ⟨m, hm⟩ τ x hx).symm, ?_⟩
  rw [pos_eq, pos_eq]
  have h1 := S13R3.prefix_eq E hlab (fun g => bankTotal γ g τ) hT ⟨m, hm⟩
  have h2 : bankLen γ (fieldAt d.out m) τ (Ioc 0 x) = bankLen γ (fieldAt d'.out (f ⟨m, hm⟩)) τ (Ioc 0 (κ ⟨m, hm⟩ * x)) := by
    rw [g11 ⟨m, hm⟩]; exact S13R1.bank_initial (hL (E ⟨m, hm⟩)) (g2 _) τ x
  exact (congrArg₂ (· + ·) h1 h2).symm

theorem Seam.indep {a d d' : CutData} {s : Side} (hG : Chords p) (hd : Lists γ p σ d) (hd' : Lists γ p σ d') (hr : RegChain γ d'.out)
    (h : Seam γ a s d' τ) : Seam γ a s d τ := by
  obtain ⟨h1, h2, -⟩ := h
  obtain ⟨h3, -, h5⟩ := matched_iff.1 h1
  have hr' := hd.reg hG hd' hr
  exact ⟨matched_iff.2 ⟨h3, Reg.fin hr' τ, h5.part fun _ _ _ => at_indep hG hd hd' hr⟩, h2, Reg.full hr' τ⟩

/-! ## Lists of the inner chain -/

theorem half_cases {z : Sph} (hz : z ∈ closure half) : (∃ w ∈ H, z = pt w) ∨ (∃ t : ℝ, z = realPt t) ∨ z = pole := by
  induction z using OnePoint.rec with
  | infty => exact .inr (.inr rfl)
  | coe w =>
    have h0 : 0 ≤ w.im := by
      have h1 : closure half ⊆ {z : Sph | z = pole ∨ ∃ w : ℂ, z = pt w ∧ 0 ≤ w.im} := by
        intro y hy
        induction y using OnePoint.rec with
        | infty => exact .inl rfl
        | coe v =>
          refine .inr ⟨v, rfl, ?_⟩
          by_contra hv
          have hO : IsOpen (pt '' {u : ℂ | u.im < 0}) := OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt Complex.continuous_im continuous_const)
          obtain ⟨y, ⟨u, hu, rfl⟩, ⟨u', hu', e⟩⟩ := mem_closure_iff.1 hy _ hO ⟨v, not_le.1 hv, rfl⟩
          obtain rfl : u' = u := OnePoint.coe_injective e
          exact lt_asymm (show 0 < u'.im from hu') hu
      rcases h1 hz with h | ⟨w', e, h⟩
      · exact (OnePoint.coe_ne_infty _ h).elim
      · obtain rfl : w = w' := OnePoint.coe_injective e
        exact h
    rcases h0.eq_or_lt with h | h
    · exact .inr (.inl ⟨w.re, congrArg pt (Complex.ext rfl h.symm)⟩)
    · exact .inl ⟨w, h, rfl⟩

theorem runs_dil {F : SphereMap} {s : Side} {C : Curve} {a b α : ℝ} {u : ℝ → ℝ} (hα : 0 < α) (h : RunsAlong F s C a b u) :
    RunsAlong (F ∘ dilation α) s C a b fun x => u (α * x) := by
  obtain ⟨h0, h1, h2, hc, hm, hi, hf⟩ := h
  have hM : MapsTo (fun x : ℝ => α * x) (Ioi 0) (Ioi 0) := fun x hx => mul_pos hα hx
  refine ⟨h0, h1, h2, hc.comp (by fun_prop) hM, fun x hx y hy hxy => hm (hM hx) (hM hy) (mul_lt_mul_of_pos_left hxy hα), ?_, fun x hx => ?_⟩
  · rw [← hi]
    refine Subset.antisymm (by rintro _ ⟨x, hx, rfl⟩; exact ⟨_, hM hx, rfl⟩) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨α⁻¹ * x, mul_pos (inv_pos.2 hα) hx, by simp only [mul_inv_cancel_left₀ hα.ne']⟩
  · rw [Function.comp_apply, S12E1.dil_real, ← hf _ (hM hx)]
    congr 2; ring

/-- **The list of the sector which corresponds to a given list of the inner chain.** -/
theorem renest {n : ℕ} {r : RawChain (Dec hWin n)} {j : Fin n} {i : Fin (n + 1)} {e d₀ f₀ f : CutData} (he : Lists γ (keep j r) σ e)
    (hd₀ : d₀.Of γ half (walls i) r) (hN : Nest e d₀ f₀) (hf₀ : Lists γ q s f₀) (hf : Lists γ q s f) (hG : Chords q) (hq : forget q = e.out) :
    ∃ d : CutData, d.Of γ half (walls i) r ∧ Nest e d f := by
  have hm : ∀ m, ∃ (m' : ℕ) (a : ℝ), (f.out m).isSome → (f₀.out m').isSome ∧ 0 < a ∧ f₀.idx m' = f.idx m ∧ (f₀.piece m').U = (f.piece m).U ∧
      (∀ z ∈ closure half, (f.piece m).F z = (f₀.piece m').F (dilation a z)) ∧ (f.piece m).a = (f₀.piece m').a := fun m => by
    by_cases h : (f.out m).isSome
    · obtain ⟨m', a, h1, h2, h3, h4, h5, h6, -, h8, -, h10, -⟩ := hf.match hG hf₀ h
      refine ⟨m', a, fun _ => ⟨h1, h2, h3, h4, fun z hz => ?_, h8⟩⟩
      rcases half_cases hz with ⟨w, hw, rfl⟩ | ⟨t, rfl⟩ | rfl
      · exact h5 w hw
      · rw [S12E1.dil_real]; exact h6 t
      · exact h10
    · exact ⟨0, 1, fun h' => (h h').elim⟩
  choose π κ hπ using hm
  have hsub : ∀ {a : ℝ}, 0 < a → MapsTo (dilation a) (closure half) (closure half) := fun {a} ha => by
    have hB : MapsTo (dilation a) half half := fun z hz => by
      rw [← Lib.PocketExist.image_dil_half ha]; exact mem_image_of_mem _ hz
    exact hB.closure (Lib.N14_2.dilationHomeo ha).continuous
  have hd0 : ∀ m, (f.out m).isSome → (d₀.out (π m)).isSome := fun m h => by rw [← hN.out]; exact (hπ m h).1
  let d : CutData := ⟨fun m => d₀.idx (π m), fun m => S12E1.dil (κ m) (d₀.piece (π m)), f.out⟩
  have hchart : ∀ m, (f.out m).isSome → EqOn (d.piece m).F ((e.piece (f.idx m)).F ∘ (f.piece m).F) (closure half) := fun m h z hz => by
    obtain ⟨-, h2, h3, -, h5, -⟩ := hπ m h
    show (d₀.piece (π m)).F (dilation (κ m) z) = (e.piece (f.idx m)).F ((f.piece m).F z)
    rw [hN.chart _ (hd0 m h) (hsub h2 hz), h3, h5 z hz]; rfl
  have hidx : ∀ m, (f.out m).isSome → e.idx (f.idx m) = d.idx m := fun m h => by
    rw [← (hπ m h).2.2.1]; exact hN.idx _ (hd0 m h)
  have hpc : ∀ m, (f.out m).isSome → ∃ l h c, r (d.idx m) = some (l, h, c) ∧ IsPiece half (walls i c) (d.piece m) := fun m hm => by
    obtain ⟨⟨l', g⟩, hg⟩ := Option.isSome_iff_exists.1 (hd0 m hm)
    obtain ⟨l, h, c, h1, h2, -⟩ := hd₀.1 _ _ _ hg
    have ha := (hπ m hm).2.1
    exact ⟨l, h, c, h1, h2.1, fun t => ⟨S12E1.chart_dil ha (h2.2 t).1, runs_dil ha (h2.2 t).2⟩⟩
  have hsame : ∀ m m', (f.out m).isSome → (f.out m').isSome → π m = π m' → m = m' := fun m m' h h' e1 => by
    refine hf.2.1 m m' h h' ?_ ?_
    · rw [← (hπ m h).2.2.1, ← (hπ m' h').2.2.1, e1]
    · rw [← (hπ m h).2.2.2.1, ← (hπ m' h').2.2.2.1, e1]
  refine ⟨d, ⟨fun m l' g hg => ?_, fun m m' h h' h1 h2 => ?_, fun k l h c e1 P hP => ?_, fun m m' h h' => ?_⟩, rfl, hidx, hchart⟩
  · have hm : (f.out m).isSome := by rw [show f.out m = _ from hg]; rfl
    obtain ⟨l, h, c, h1, h2⟩ := hpc m hm
    refine ⟨l, h, c, h1, h2, ?_⟩
    obtain ⟨l₁, h₁, c₁, e1, hp, hg1⟩ := hf.entry hm
    have hn : (e.out (f.idx m)).isSome := hq ▸ hf.isSome hm
    obtain ⟨l₂, h₂, c₂, e2, hP, hg2⟩ := he.entry hn
    have e3 : h₁ = fieldAt e.out (f.idx m) := by rw [← hq]; exact (fieldAt_forget e1).symm
    have e4 : h₂ = h := by
      rw [hidx m hm, keep, RawChain.map, h1] at e2
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at e2
      exact e2.2.1.symm
    rw [S13S1.chg_nested γ hP hp h2 (hchart m hm), ← e4, ← hg2, ← e3, ← hg1]
    show g = (((d.out m).map Prod.snd).getD 0)
    rw [hg]; rfl
  · exact hsame m m' h h' (hd₀.2.1 _ _ (hd0 m h) (hd0 m' h') h1 h2)
  · obtain ⟨m₀, h1, h2, h3⟩ := hd₀.2.2.1 k l h c e1 P hP
    have h1' : (f₀.out m₀).isSome := by rwa [hN.out]
    obtain ⟨m, a, h4, -, h5, h6, -⟩ := hf₀.match hG hf h1'
    have e2 : π m = m₀ := hf₀.2.1 _ _ (hπ m h4).1 h1' ((hπ m h4).2.2.1.trans h5) ((hπ m h4).2.2.2.1.trans h6)
    exact ⟨m, h4, by show d₀.idx (π m) = k; rw [e2, h2], by show (d₀.piece (π m)).U = P.U; rw [e2, h3]⟩
  · have h1 := hf.2.2.2 m m' h h'
    have h2 := hf₀.2.2.2 (π m) (π m') (hπ m h).1 (hπ m' h').1
    rw [(hπ m h).2.2.1, (hπ m' h').2.2.1, ← (hπ m h).2.2.2.2.2, ← (hπ m' h').2.2.2.2.2] at h2
    exact (h1.trans h2.symm).trans (by rw [hN.out]; exact hd₀.2.2.2 _ _ (hd0 m h) (hd0 m' h'))

end MoT.S13M
