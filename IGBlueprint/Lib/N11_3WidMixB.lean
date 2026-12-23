import IGBlueprint.Lib.N11_3FinMix
import IGBlueprint.Lib.N11_3WidMix

/-! # Node 11.3 for wider gates: the mixed comparison is valid -/

set_option autoImplicit false
noncomputable section

open Filter
open Topology
open Set
open Function
open IGBlueprint.Lib.N11_1FinSta hiding capOf cap_sub closure_common common_rel common_sub core_bd
  core_closed core_cont core_half core_inj core_maps core_zero gateT_compact gate_cont gate_half
  gate_inj gate_ne left_dense left_mem left_off leg_core leg_of offWall offWall_pre offWall_sub
  one_mem rect_sub right_cap right_not right_off right_pre transverse_compact transverse_dense
  transverse_eq transverse_pre transverse_sub wall_closed wall_ne walls
open IGBlueprint.Lib.Wid.N11_1FinSta

namespace IGBlueprint.Lib.Wid.N11_3Fin

open IGBlueprint.Lib.N11_3Fin

variable [Tall]

open IGBlueprint

variable {n N : ℕ} {B δ : ℝ}

theorem zero_trans {t : ℝ} (ht : t ∈ Icc (0 : ℝ) Hh) : ((t : ℂ) * Complex.I) ∈ transverse := by
  rw [transverse_eq]; exact ⟨t, ht, rfl⟩

/-- The pole is in one cap at most. -/
theorem cap_unique {P : Partition n} (h : P.valid N B δ) {i j : Fin n} (hij : i ≠ j) (hi : P.inCap i pole)
    (hj : P.inCap j pole) : False := by
  have hw : ∀ {i j : Fin n}, i ≠ j → P.gate j '' transverse ⊆ offWall P i := fun {i j} hij => by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨p, hp, e⟩ := left_mem h j hz.1 hz.2.le
    refine ⟨p, ⟨hp, fun h1 => ?_⟩, e⟩
    rw [e] at h1
    exact disjoint_left.1 (h.2.2.2.1 i j hij) (image_mono transverse_sub h1) (mem_image_of_mem _ hz.1)
  have hsub : ∀ {i j : Fin n}, i ≠ j → P.inCap i pole → P.inCap j pole → capOf P i ⊆ capOf P j := fun {i j} hij hi hj => by
    have h1 : capOf P j = connectedComponentIn (closure half \ (P.gate j '' transverse)) pole := connectedComponentIn_eq hj
    rw [h1]
    refine isPreconnected_connectedComponentIn.subset_connectedComponentIn hi fun p hp => ⟨(cap_sub P i hp).1, fun h2 => ?_⟩
    exact disjoint_left.1 (cap h i hi) (hw hij h2) hp
  have heq : capOf P i = capOf P j := Subset.antisymm (hsub hij hi hj) (hsub hij.symm hj hi)
  -- the foot of the wall `j` is a limit of its cap
  set t : ℂ := ((1 / 2 : ℝ) : ℂ) * Complex.I with ht
  have htm : t ∈ transverse := zero_trans ⟨by norm_num, by linarith [one_le_Hh]⟩
  have htl : P.gate j t ∈ closure (capOf P j) := by
    have h1 : ContinuousWithinAt (P.gate j) {z ∈ withRails | 0 < z.re} t := (gate_cont h j t htm.1).mono fun z hz => hz.1
    have h2 : t ∈ closure {z ∈ withRails | 0 < z.re} := by
      refine mem_closure_of_tendsto (f := fun e : ℝ => t + e) (b := 𝓝[>] 0) ?_ ?_
      · have : Continuous fun e : ℝ => t + e := by fun_prop
        have h3 := this.tendsto 0
        simp only [Complex.ofReal_zero, add_zero] at h3
        exact h3.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with e he
        have h4 : (t + e : ℂ).re = e := by simp [ht]
        have h5 : (t + e : ℂ).im = 1 / 2 := by simp [ht]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [h4, abs_of_pos he.1]; linarith [he.2]
        · rw [h5]; constructor <;> linarith [one_le_Hh]
        · rw [h4]; exact he.1
    refine closure_mono ?_ (h1.mem_closure_image h2)
    rintro _ ⟨z, hz, rfl⟩; exact right_cap h j hz.1 hz.2
  have hto := hw hij (mem_image_of_mem (P.gate j) htm)
  have h3 : P.gate j t ∈ capOf P i := by
    have h4 : IsPreconnected (insert (P.gate j t) (capOf P i)) :=
      IsPreconnected.subset_closure (isPreconnected_connectedComponentIn (F := closure half \ (P.gate i '' transverse)) (x := P.gate i (1 + rCenter)))
        (subset_insert _ _) (insert_subset (by rw [← heq] at htl; exact htl) subset_closure)
    have h5 : capOf P i = connectedComponentIn (closure half \ (P.gate i '' transverse)) pole := connectedComponentIn_eq hi
    rw [h5]
    exact h4.subset_connectedComponentIn (mem_insert_of_mem _ hi)
      (insert_subset (offWall_sub h i hto) (cap_sub P i)) (mem_insert _ _)
  exact disjoint_left.1 (cap h i hi) hto h3

/-- A point which one core sends to the pole is sent there by the other core. -/
theorem pole_both {C : Comparison n} (hC : C.valid N B δ) (t : Bool) {p : Sph} (hp : p ∈ closure half)
    (h : (C.A t).core p = pole) : (C.A (!t)).core p = pole := by
  have hv := hC.2.2.2.1
  have hph : p ∉ half := fun h1 => N17_2Comp.pole_not_mem_half (h ▸ (core_half (hv t) h1).1)
  have hw : (C.A t).core p ∉ (C.A t).wall := fun h1 => (wall_ne (hv t) h1).2.1 h
  have hr : C.before.d.sameReading C.alt.d (C.before.core p) (C.alt.core p) :=
    hC.2.2.1.2.1 p ⟨hp, hph⟩ fun h1 => hw (wall_same hC false t hp h1)
  rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨s, x, hx, y, hy, h1, h2, h3⟩ <;> cases t
  · exact h2
  · exact h1
  · exact absurd (h.symm.trans h1) (OnePoint.infty_ne_coe _)
  · exact absurd (h.symm.trans h2) (OnePoint.infty_ne_coe _)
  · exact absurd (h.symm.trans h1) (OnePoint.infty_ne_coe _)
  · exact absurd (h.symm.trans h2) (OnePoint.infty_ne_coe _)

/-- **The first partitions of `A` and `D` form a valid comparison.** -/
theorem mix {A D : Comparison n} (hA : A.valid N B δ) (hD : D.valid N B δ) (hd : A.alt.d = D.alt.d)
    (hpl : ∀ i, EqOn (A.before.place i) (D.before.place i) withRails) (hn : 0 < n) {S : PrefixStop} (hS : S.Valid)
    {keep : Set Curve} (hk : MeasurableSet keep) : (mixC A D S keep).valid N B δ := by
  have va := hA.2.2.2.1
  have vd := hD.2.2.2.1
  have hg := alt_gate hA hD hd hpl
  obtain ⟨hw, hcm⟩ := alt_common hA hD hg hn
  have sa : StripChart A.alt.core A.alt.common (pt 0) (A.alt.core pole) := (va true).2.2.2.2.1
  have sd : StripChart D.alt.core A.alt.common (pt 0) (D.alt.core pole) := by rw [hcm]; exact (vd true).2.2.2.2.1
  have hch : A.alt.common ⊆ half := fun p hp => (common_sub (va true) hp).1
  set φ := chg D.alt.core A.alt.core with hφ
  have hs : ∀ {p}, p ∈ closure half → φ p ∈ closure half ∧ D.alt.core (φ p) = A.alt.core p := chg_spec sa sd
  have hsh : ∀ {p}, p ∈ closure half → (φ p ∈ half ↔ p ∈ half) := chg_half sa sd
  have sφ := chg_strip hch sa sd
  have hv' : (mvP A D).valid N B δ := by
    have h0 := vd false
    have hcD : D.before.common ⊆ half := fun p hp => (common_sub h0 hp).1
    have h1 := N17_2Comp.stripChart_comp (fun h => N17_2Comp.pole_not_mem_half (hcD h)) h0.2.2.2.2.1 sφ subset_rfl
    have h2 : (mvP A D).common = D.before.common := by
      show (D.before.core ∘ φ) '' half = D.before.core '' half
      rw [image_comp, sφ.1.1.1.2.2.1.image_eq]
    refine ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, ?_, ?_, fun i z hz => ?_⟩
    · rw [h2]
      have h3 := h1
      have e3 : D.before.core (pt 0) = pt 0 := core_zero h0
      have e4 : (D.A false).core (pt 0) = pt 0 := e3
      rw [e4] at h3
      exact h3
    · rw [h2]; exact h0.2.2.2.2.2.1
    · rw [h2]; exact h0.2.2.2.2.2.2 i z hz
  have hred : ∀ p ∈ closure half \ half, A.before.core p ∉ A.before.wall → D.before.core (φ p) ∉ D.before.wall := by
    intro p hp h1 h2
    have h3 := wall_same hD false true (hs hp.1).1 h2
    have h4 : D.alt.core (φ p) ∈ D.alt.wall := h3
    rw [(hs hp.1).2, ← hw] at h4
    exact h1 (wall_same hA true false hp.1 h4)
  refine ⟨hS, hk, ⟨fun p hp => ?_, fun p hp h1 => ?_, ?_⟩, fun t => ?_, fun i => hpl i, fun i z hz => ?_⟩
  · have h1 := hA.2.2.1.1 hp
    have h2 := hD.2.2.1.1 (hs hp).1
    simp only [Function.comp_apply] at h1 h2
    rw [(hs hp).2, ← hd] at h2
    exact h1.trans h2.symm
  · have h2 := hA.2.2.1.2.1 p hp h1
    have h3 := hD.2.2.1.2.1 (φ p) ⟨(hs hp.1).1, fun h => hp.2 ((hsh hp.1).1 h)⟩ (hred p hp h1)
    rw [(hs hp.1).2, ← hd] at h3
    exact sameReading_trans h2 (sameReading_symm h3)
  · have key : ∀ p ∈ closure half, A.alt.core p = pole →
        A.before.core p = pole ∧ D.before.core (φ p) = pole := fun p hp h1 =>
      ⟨pole_both hA true hp h1, pole_both hD true (hs hp).1 ((hs hp).2.trans h1)⟩
    rcases hA.2.2.1.2.2 with ⟨ζ, hζ, h0, h1⟩ | ⟨i, h0, h1⟩
    · exact Or.inl ⟨ζ, hζ, key ζ hζ h1⟩
    rcases hD.2.2.1.2.2 with ⟨ζ, hζ, h0', h1'⟩ | ⟨j, h0', h1'⟩
    · obtain ⟨p, hp, e⟩ : pole ∈ A.alt.core '' closure half := by
        rw [strip_image sa, ← strip_image sd]; exact ⟨ζ, hζ, h1'⟩
      exact Or.inl ⟨p, hp, key p hp e⟩
    · have h2 : A.alt.inCap j pole := by
        have e1 : A.alt.gate j '' transverse = D.alt.gate j '' transverse := image_congr fun z hz => hg j hz.1
        have e2 : A.alt.gate j (1 + rCenter) = D.alt.gate j (1 + rCenter) := hg j (rect_sub one_mem.1)
        show pole ∈ connectedComponentIn (closure half \ (A.alt.gate j '' transverse)) (A.alt.gate j (1 + rCenter))
        rw [e1, e2]; exact h1'
      by_cases hij : i = j
      · subst hij; exact Or.inr ⟨i, h0, h0'⟩
      · exact (cap_unique (va true) hij h1 h2).elim
  · cases t
    · exact va false
    · exact hv'
  · have h1 := hA.2.2.2.2.2 i z hz
    have h2 := hD.2.2.2.2.2 i z hz
    rw [hg i hz.1, hd] at h1
    exact sameReading_trans h1 (sameReading_symm h2)

end IGBlueprint.Lib.Wid.N11_3Fin
