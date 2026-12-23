import IGBlueprint.Lib.N11_1FinStaCap
import IGBlueprint.Lib.N42_1FinCum
import IGBlueprint.Lib.N11_1WidStaCap

/-!
# Node 11.1 for wider gates: the two launches of one half-plane

`start`: a valid comparison gives two launches of one half-plane. The common half-plane is moved by a real Moebius
map that fixes `0` and sends the pole to the common target or into the wall that cuts it off.
-/

set_option autoImplicit false
noncomputable section

open Set
open Filter
open Topology
open Metric
open scoped Classical

namespace IGBlueprint.Lib.Wid.N11_1FinSta

open IGBlueprint.Lib.N11_1FinSta

variable [Tall]

open IGBlueprint
open IGBlueprint.Lib
open IGBlueprint.Lib.N10_8Fin (mem_closed pt_inj)
open IGBlueprint.Lib.N16_1Fin (Mob)

variable {n N : ℕ} {B δ k : ℝ} {C : Comparison n}

/-- The two cores meet a wall at the same points. -/
theorem wall_iff (h : C.valid N B δ) (t t' : Bool) (i : Fin n) {p : Sph} (hp : p ∈ closure half)
    (h1 : (C.A t).core p ∈ (C.A t).gate i '' transverse) :
    (C.A t').core p ∈ (C.A t').gate i '' transverse := by
  obtain ⟨z, hz, e⟩ := h1
  obtain ⟨p', hp', h2⟩ := walls h i hz
  have h3 : p' = p := core_inj (h.2.2.2.1 t) hp' hp ((h2 t).trans e)
  rw [← h3, h2 t']
  exact mem_image_of_mem _ hz

theorem wall_same (h : C.valid N B δ) (t t' : Bool) {p : Sph} (hp : p ∈ closure half)
    (h1 : (C.A t).core p ∈ (C.A t).wall) : (C.A t').core p ∈ (C.A t').wall := by
  obtain ⟨i, hi⟩ := mem_iUnion.1 h1
  exact mem_iUnion.2 ⟨i, wall_iff h t t' i hp hi⟩

/-- **The change of the half-plane.** -/
theorem move (h : C.valid N B δ) : ∃ m, Mob m ∧ m (pt 0) = pt 0 ∧
    (∀ t, ∃ E, N11_1FinSta.Leg ((C.A t).core ∘ m) (C.A t).wall E) ∧
    ((∀ t, (C.A t).core (m pole) = pole) ∨ ∀ t, (C.A t).core (m pole) ∈ (C.A t).wall) := by
  have hv := h.2.2.2.1
  rcases h.2.2.1.2.2 with ⟨ζ, hζ, h0, h1⟩ | ⟨i, h0, h1⟩
  · have hc : ∀ t, (C.A t).core ζ = pole := fun t => by cases t; exacts [h0, h1]
    obtain ⟨m, hm, hm0, hm1⟩ := exists_move hζ
      (fun h2 => pole_not (hc false ▸ (core_half (hv false) h2).1))
      (fun h2 => OnePoint.coe_ne_infty _ ((core_zero (hv false)).symm.trans (h2 ▸ hc false)))
    have hc' : ∀ t, (C.A t).core (m pole) = pole := fun t => hm1.symm ▸ hc t
    exact ⟨m, hm, hm0, fun t => ⟨_, leg_core (hv t) hm (hc' t)⟩, Or.inl hc'⟩
  · have hr : rCenter ∈ transverse := by
      have e1 : (rCenter : ℂ).re = 0 := by simp [rCenter]
      have e2 : (rCenter : ℂ).im = Hh / 2 := by simp [rCenter]
      refine ⟨⟨?_, ?_, ?_⟩, e1⟩ <;> simp only [e1, e2] <;> first | linarith [Hh_pos] | norm_num
    obtain ⟨ζ, hζ, hc⟩ := walls h i hr
    have hW : ∀ t, (C.A t).core ζ ∈ (C.A t).wall := fun t => by
      rw [hc t]; exact mem_iUnion.2 ⟨i, mem_image_of_mem _ hr⟩
    obtain ⟨m, hm, hm0, hm1⟩ := exists_move hζ (fun h2 => (core_half (hv false) h2).2 (hW false))
      (fun h2 => (wall_ne (hv false) (hW false)).2.2 (by rw [h2]; exact core_zero (hv false)))
    refine ⟨m, hm, hm0, fun t => leg_cap (hv t) hm i ?_ (hm1.symm ▸ hc t), Or.inr fun t => hm1.symm ▸ hW t⟩
    cases t; exacts [h0, h1]

/-- The point of the wall `i` in the moved half-plane. -/
def foot (P : Partition n) (m : SphereMap) (i : Fin n) (z : ℂ) : Sph :=
  InverseOn (P.core ∘ m) (closure half) (P.gate i z)

/-- **A wall between two free points has its foot between them.** -/
theorem gap {P : Partition n} (h : P.valid N B δ) {m : SphereMap} (hm : Mob m) {E : Set Sph}
    (hL : N11_1FinSta.Leg (P.core ∘ m) P.wall E) (i : Fin n) {x y u : ℝ} (hx : x ∈ free (P.core ∘ m) P.wall)
    (hy : y ∈ free (P.core ∘ m) P.wall) (h1 : x < u) (h2 : u < y)
    (hu : P.core (m (realPt u)) ∈ P.gate i '' transverse) :
    x < (value (foot P m i 0)).re ∧ (value (foot P m i 0)).re < y ∧
      (value (foot P m i 0)).re ∉ free (P.core ∘ m) P.wall := by
  have hsp : ∀ z ∈ transverse, foot P m i z ∈ closure half ∧ P.core (m (foot P m i z)) = P.gate i z := fun z hz => by
    obtain ⟨p, hp, e⟩ := left_mem h i hz.1 hz.2.le
    obtain ⟨p', hp', rfl⟩ := (mob_closed hm).surjOn hp
    exact Classical.epsilon_spec (p := fun x => x ∈ closure half ∧ (P.core ∘ m) x = P.gate i z) ⟨p', hp', e⟩
  have hc : ContinuousOn (foot P m i) transverse :=
    (N14_1.continuousOn_inverseOn isClosed_closure.isCompact hL.cont hL.inj).comp
      ((gate_cont h i).mono transverse_sub) fun z hz => ⟨_, hsp z hz⟩
  have hw : ∀ z ∈ transverse, P.core (m (foot P m i z)) ∈ P.wall := fun z hz => by
    rw [(hsp z hz).2]; exact mem_iUnion.2 ⟨i, mem_image_of_mem _ hz⟩
  have h0 : (0 : ℂ) ∈ transverse := ⟨⟨by simp, by simp⟩, by simp⟩
  set A : Set Sph := foot P m i '' transverse with hA
  have hAp : IsPreconnected A := transverse_pre.image _ hc
  have huA : realPt u ∈ A := by
    obtain ⟨z, hz, e⟩ := hu
    exact ⟨z, hz, hL.inj (hsp z hz).1 (real_mem u) ((hsp z hz).2.trans e)⟩
  have hreal : ∀ p ∈ A, p = pole ∨ ∃ v : ℝ, p = realPt v ∧ v ≠ x ∧ v ≠ y := by
    rintro _ ⟨z, hz, rfl⟩
    rcases closed_cases (hsp z hz).1 with h3 | h3 | ⟨v, h3⟩
    · exact absurd (hw z hz) (hL.upW _ h3)
    · exact Or.inl h3
    · have h4 := hw z hz
      rw [h3] at h4
      exact Or.inr ⟨v, h3, fun e => hx (e ▸ h4), fun e => hy (e ▸ h4)⟩
  set O : Set Sph := pt '' {z : ℂ | x < z.re ∧ z.re < y} with hO
  have hOo : IsOpen O := N11_1FinGeo.pt_open.isOpenMap _
    ((isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const))
  set O' : Set Sph := (realPt '' Icc x y)ᶜ with hO'
  have hOo' : IsOpen O' := (isCompact_Icc.image
    (OnePoint.continuous_coe.comp Complex.continuous_ofReal)).isClosed.isOpen_compl
  have hinj : ∀ {v v' : ℝ}, realPt v = realPt v' → v = v' := fun e => Complex.ofReal_injective (pt_inj e)
  have hcov : A ⊆ O ∪ O' := fun p hp => by
    rcases hreal p hp with rfl | ⟨v, rfl, h3, h4⟩
    · right; rintro ⟨w, -, e⟩; exact OnePoint.coe_ne_infty _ e
    · by_cases h5 : v ∈ Icc x y
      · exact Or.inl ⟨(v : ℂ), ⟨by simpa using lt_of_le_of_ne h5.1 h3.symm,
          by simpa using lt_of_le_of_ne h5.2 h4⟩, rfl⟩
      · right; rintro ⟨w, hw', e⟩; exact h5 (hinj e ▸ hw')
  have hfA : foot P m i 0 ∈ A := mem_image_of_mem _ h0
  have hfO : foot P m i 0 ∈ O := by
    by_contra h3
    obtain ⟨p, hp, ⟨z, hz, rfl⟩, h5⟩ := hAp O O' hOo hOo' hcov
      ⟨_, huA, (u : ℂ), ⟨by simpa using h1, by simpa using h2⟩, rfl⟩ ⟨_, hfA, (hcov hfA).resolve_left h3⟩
    rcases hreal _ hp with e | ⟨v, e, -, -⟩
    · exact OnePoint.coe_ne_infty _ e
    · have e1 := pt_inj e
      subst e1
      exact h5 ⟨v, ⟨le_of_lt (by simpa using hz.1), le_of_lt (by simpa using hz.2)⟩, rfl⟩
  rcases hreal _ hfA with e | ⟨v, e, -, -⟩
  · obtain ⟨z, -, e1⟩ := hfO
    exact absurd (e1.trans e) (OnePoint.coe_ne_infty _)
  · have h3 := hw 0 h0
    obtain ⟨z, hz, e1⟩ := hfO
    have e2 : (value (foot P m i 0)).re = v := by rw [e]; rfl
    have e3 : z.re = v := by rw [pt_inj (e1.trans e)]; exact Complex.ofReal_re v
    rw [e2]
    refine ⟨e3 ▸ hz.1, e3 ▸ hz.2, fun h4 => h4 ?_⟩
    rw [e] at h3; exact h3

/-- **The heights agree near a free point.** -/
theorem heights (h : C.valid N B δ) {m : SphereMap} (hm : Mob m) (hm0 : m (pt 0) = pt 0) {E : Bool → Set Sph}
    (hL : ∀ t, N11_1FinSta.Leg ((C.A t).core ∘ m) (C.A t).wall (E t))
    (hG : ∀ t, free ((C.A t).core ∘ m) (C.A t).wall = free ((C.A false).core ∘ m) (C.A false).wall) {x : ℝ}
    (hx : x ∈ free ((C.A false).core ∘ m) (C.A false).wall) :
    ∀ᶠ y in 𝓝[≠] x, (C.A false).d.w.heights k (bb ((C.A false).core ∘ m) y) =
      (C.A true).d.w.heights k (bb ((C.A true).core ∘ m) y) := by
  have hfin : ∀ t, ∀ᶠ y in 𝓝[≠] x, bb ((C.A t).core ∘ m) y ∉ (C.A t).d.w.marks := fun t => by
    set F : Set ℝ := {y ∈ free ((C.A t).core ∘ m) (C.A t).wall | bb ((C.A t).core ∘ m) y ∈ (C.A t).d.w.marks}
    have hF : F.Finite := by
      refine Set.Finite.of_finite_image ((N4_1.marks_finite (C.A t).d.w).subset ?_)
        ((hL t).bb_inj.mono fun y hy => hy.1)
      rintro _ ⟨y, hy, rfl⟩; exact hy.2
    have h1 : (F \ {x})ᶜ ∈ 𝓝 x := (hF.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h2 => h2.2 rfl
    filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds ((hL t).op.mem_nhds (hG t ▸ hx)),
      self_mem_nhdsWithin] with y h2 h3 h4 h5
    exact h2 ⟨⟨h3, h5⟩, h4⟩
  have h0 : ∀ᶠ y in 𝓝[≠] x, y ≠ 0 := by
    by_cases h1 : x = 0
    · subst h1; exact self_mem_nhdsWithin
    · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds h1)
  filter_upwards [hfin false, hfin true, h0, nhdsWithin_le_nhds ((hL false).op.mem_nhds hx)] with y h1 h2 h3 h4
  have hcl := hm.closed (real_mem y)
  have hn : m (realPt y) ∉ half := fun h5 => by
    obtain ⟨p, hp, e⟩ := hm.half.surjOn h5
    exact real_not y (hm.bij.1 e ▸ hp)
  have e0 : (C.A false).core (m (realPt y)) = realPt (bb ((C.A false).core ∘ m) y) := (hL false).real_eq h4
  have e1 : (C.A true).core (m (realPt y)) = realPt (bb ((C.A true).core ∘ m) y) :=
    (hL true).real_eq ((hG true).symm ▸ h4)
  have hinj : ∀ {v v' : ℝ}, realPt v = realPt v' → v = v' := fun e => Complex.ofReal_injective (pt_inj e)
  rcases h.2.2.1.2.1 _ ⟨hcl, hn⟩ h4 with h5 | h5 | ⟨s, r, hr, r', hr', h5, h6, h7⟩
  · exact absurd (e0.symm.trans h5.1) (OnePoint.coe_ne_infty _)
  · refine absurd ?_ h3
    have h6 : (C.A false).core (m (realPt y)) = (C.A false).core (m (pt 0)) := by
      rw [hm0, core_zero (h.2.2.2.1 false)]; exact h5.1
    have h7 := (hL false).inj (real_mem y) (mem_closed.2 (by simp)) h6
    exact hinj (h7.trans N7_3Fin.realPt_zero.symm)
  · have e2 : bb ((C.A false).core ∘ m) y = r := hinj (e0.symm.trans h5)
    have e3 : bb ((C.A true).core ∘ m) y = r' := hinj (e1.symm.trans h6)
    rw [e2] at h1 ⊢
    rw [e3] at h2 ⊢
    rw [N42_1Fin.heights_cum (h.2.2.2.1 false).1.1.1 hr h1, N42_1Fin.heights_cum (h.2.2.2.1 true).1.1.1 hr' h2]
    exact congrArg (fun c => s.sign * lam k * (1 + c)) h7

end IGBlueprint.Lib.Wid.N11_1FinSta

namespace IGBlueprint.Lib.Wid.N11_1FinDefs

open IGBlueprint.Lib.N11_1FinDefs

variable [Tall]

open IGBlueprint
open IGBlueprint.Lib
open IGBlueprint.Lib.N11_1FinSta hiding capOf cap_sub closure_common common_rel common_sub core_bd
  core_closed core_cont core_half core_inj core_maps core_zero gateT_compact gate_cont gate_half
  gate_inj gate_ne left_dense left_mem left_off leg_core leg_of offWall offWall_pre offWall_sub
  one_mem rect_sub right_cap right_not right_off right_pre transverse_compact transverse_dense
  transverse_eq transverse_pre transverse_sub wall_closed wall_ne walls
open IGBlueprint.Lib.Wid.N11_1FinSta

/-- **A valid comparison gives two launches of one half-plane.** -/
theorem start : Start := by
  intro k δ B n N _ _ C h
  have hv := h.2.2.2.1
  obtain ⟨m, hm, hm0, hE, hend⟩ := move h
  choose E hL using hE
  set G : Set ℝ := free ((C.A false).core ∘ m) (C.A false).wall with hGd
  have hG : ∀ t, free ((C.A t).core ∘ m) (C.A t).wall = G := fun t => by
    ext x
    exact ⟨fun h1 h2 => h1 (wall_same h _ _ (hm.closed (real_mem x)) h2),
      fun h1 h2 => h1 (wall_same h _ _ (hm.closed (real_mem x)) h2)⟩
  have hz : ∀ t, ((C.A t).core ∘ m) (realPt 0) = pt 0 := fun t => by
    rw [N7_3Fin.realPt_zero]
    show (C.A t).core (m (pt 0)) = pt 0
    rw [hm0, core_zero (hv t)]
  have h0 : ∀ t, (0 : ℝ) ∈ free ((C.A t).core ∘ m) (C.A t).wall := fun t h1 => (wall_ne (hv t) h1).2.2 (hz t)
  choose a ha ha0 using fun t => (hL t).arg (h0 t)
  refine ⟨⟨fun t => (C.A t).d.w, fun t => localCoord ((C.A t).core ∘ m), a, fun t => bb ((C.A t).core ∘ m), G,
    (Finset.univ.image fun i => (value (foot (C.A false) m i 0)).re).filter (· ∉ G)⟩, m, ?_, ?_⟩
  · exact {
      ready := fun t => (hv t).1.1
      diff := fun t => (hL t).holo
      inj := fun t => (hL t).inj_H
      maps := fun t => (hL t).maps_H
      lift := ha
      op := (hL false).op
      zero := h0 false
      base := fun t => by
        show (value (((C.A t).core ∘ m) (realPt 0))).re = 0
        rw [hz t]; exact Complex.zero_re
      ext := fun t x hx => (hL t).ext (hG t ▸ hx)
      mono := fun t => by have := (hL t).mono; rwa [hG t] at this
      arg := fun t x hx => ha0 t x (hG t ▸ hx)
      heights := fun x hx => heights h hm hm0 hL hG hx
      off := fun x hx => (Finset.mem_filter.1 hx).2
      gaps := fun x hx y hy _ => by
        by_cases h1 : Icc x y ⊆ G
        · exact Or.inl h1
        obtain ⟨u, hu, huG⟩ := not_subset.1 h1
        have h2 : ((C.A false).core ∘ m) (realPt u) ∈ (C.A false).wall := not_not.1 huG
        obtain ⟨i, hi⟩ := mem_iUnion.1 h2
        have h3 := gap (hv false) hm (hL false) i hx hy (lt_of_le_of_ne hu.1 fun e => huG (e ▸ hx))
          (lt_of_le_of_ne hu.2 fun e => huG (e ▸ hy)) hi
        exact Or.inr ⟨_, Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), h3.2.2⟩, h3.1, h3.2.1⟩ }
  · exact {
      word := fun _ => rfl
      bij := hm.half
      bij' := mob_closed hm
      cont := hm.cont.continuousOn
      zero := hm0
      map := fun t z hz' => (hL t).pt_H hz'
      wall := fun t x hx => ((hL t).real_eq (hG t ▸ hx)).symm
      gen := fun t p hp hW => by
        rcases closed_cases hp.1 with h1 | rfl | ⟨x, rfl⟩
        · exact absurd h1 hp.2
        · rcases hend with h1 | h1
          · exact Or.inr ⟨rfl, h1⟩
          · exact absurd (h1 t) hW
        · exact Or.inl ⟨x, hG t ▸ hW, rfl⟩ }

end IGBlueprint.Lib.Wid.N11_1FinDefs
