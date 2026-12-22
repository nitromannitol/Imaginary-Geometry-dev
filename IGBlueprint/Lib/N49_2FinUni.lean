import IGBlueprint.Lib.N49_2FinGlu
import IGBlueprint.Lib.N49_2FinMov

/-!
# Node 49.2, step `UnionStep`: the union of nested blocks

`block_clock`: the time of a block is an increasing function of the time of the curve. `Par`: the union, with its clocks. `unionStep`: the
step.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N49_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N36_2Fin (NC run_iso same_clock cont)
open IGBlueprint.Lib.N49_1Fin (Crd crd_of crd_eq openH pt_inj)

local notation "I" => unitInterval

variable {A B : Curve} {f : SphereMap} {U : Region}

/-- Between two times there is a time of a point which is visited once. -/
theorem sparse_mem (h : N36_2Fin.Sparse A) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a < b) :
    ∃ t ∈ Ioo a b, ∃ v ∈ H, A.times (pt v) = {t} := by
  obtain ⟨t, ⟨v, hv, ht⟩, htab⟩ := Metric.mem_closure_iff.1 (h.2 (show (a+b)/2 ∈ I from ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩))
    ((b-a)/4) (by linarith)
  rw [Real.dist_eq, abs_lt] at htab
  exact ⟨t, ⟨by linarith, by linarith⟩, v, hv, ht⟩

theorem run_of_times {t : ℝ} {x : Sph} (h : A.times x = {t}) : t ∈ I ∧ A.run t = x := by
  have h1 : t ∈ A.times x := by rw [h]; rfl
  exact h1

/-- The image of a curve is constant on no interval. -/
theorem nc_chart (h : N36_2Fin.Sparse B) (hf : Extended f half U) : NC (f ∘ B.run) := by
  intro a ha b hb hab
  have hm : (a+b)/2 ∈ I := ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩
  obtain ⟨t, ht, v, hv, e⟩ := sparse_mem h ha hm (by linarith)
  obtain ⟨t', ht', v', hv', e'⟩ := sparse_mem h hm hb (by linarith)
  by_contra hn
  push Not at hn
  have h1 := hn t ⟨ht.1.le, by linarith [ht.2]⟩
  have h2 := hn t' ⟨by linarith [ht'.1], ht'.2.le⟩
  have h3 : f (B.run t) = f (B.run t') := h1.trans h2.symm
  rw [(run_of_times e).2, (run_of_times e').2] at h3
  have h4 : pt v = pt v' := hf.1.2.2.1.injOn ⟨v, hv, rfl⟩ ⟨v', hv', rfl⟩ h3
  rw [h4, e'] at e
  have h5 : t' = t := singleton_eq_singleton_iff.1 e
  linarith [ht.2, ht'.1]

theorem cont_chart (hB : B.trace = closure half) (hf : Extended f half U) : ContinuousOn (f ∘ B.run) I :=
  hf.2.comp (cont B).continuousOn fun t ht => hB ▸ ⟨t, ht, rfl⟩

theorem mem_region {t : ℝ} : t ∈ A.inRegion U ↔ t ∈ I ∧ A.run t ∈ U := Iff.rfl

theorem region_I : A.inRegion U ⊆ I := fun _ h => h.1

/-- **The time of a block** is an increasing function of the time of the curve. -/
theorem block_clock0 (hA : NC A.run) (hB : N36_2Fin.Sparse B) (tB : B.trace = closure half) (hf : Extended f half U)
    (h1 : A.singleBlock U) (h2 : A.inBlock U = B.map f) :
    ∃ ι : I → I, StrictMono ι ∧ Continuous ι ∧ (∀ t, A.run (ι t) = f (B.run t)) ∧ ∀ t : I, A.run t ∈ U → ∃ s, ι s = t := by
  obtain ⟨⟨r, hr⟩, h3, h4⟩ := h1
  set u := A.firstIn U with hu
  set w := A.lastIn U with hw
  have bb : BddBelow (A.inRegion U) := ⟨0, fun s hs => hs.1.1⟩
  have ba : BddAbove (A.inRegion U) := ⟨1, fun s hs => hs.1.2⟩
  have u0 : 0 ≤ u := le_csInf ⟨r, hr⟩ fun s hs => hs.1.1
  have w1 : w ≤ 1 := csSup_le ⟨r, hr⟩ fun s hs => hs.1.2
  have ur : u ≤ r := csInf_le bb hr
  have rw' : r ≤ w := le_csSup ba hr
  have hlt : u < w := by
    refine lt_of_le_of_ne (ur.trans rw') fun e => ?_
    have h5 : (A.inBlock U).trace = A.run '' Icc u w := N15_1.trace_part A u0 (ur.trans rw') w1
    rw [h4, ← e, Icc_self, image_singleton] at h5
    have h6 : ∀ z ∈ H, f (pt z) = A.run u := fun z hz => by
      have : f (pt z) ∈ closure U := subset_closure (hf.1.2.2.1.mapsTo ⟨z, hz, rfl⟩)
      rw [h5] at this; exact this
    have hI : Complex.I ∈ H := by show (0:ℝ) < Complex.I.im; simp
    have h2I : (2 * Complex.I : ℂ) ∈ H := by show (0:ℝ) < (2 * Complex.I : ℂ).im; simp
    have h7 := pt_inj (hf.1.2.2.1.injOn ⟨_, hI, rfl⟩ ⟨_, h2I, rfl⟩ ((h6 _ hI).trans (h6 _ h2I).symm))
    have h8 := congrArg Complex.im h7
    simp at h8
  have hin : ∀ s ∈ I, u + (w - u) * s ∈ I := fun s hs => by
    have h5 := mul_nonneg (sub_nonneg.2 hlt.le) hs.1
    have h6 := mul_le_of_le_one_right (sub_nonneg.2 hlt.le) hs.2
    exact ⟨by linarith, by linarith⟩
  have n1 : NC fun s => A.run (u + (w - u) * s) := fun a ha b hb hab => by
    have hd : 0 < w - u := sub_pos.2 hlt
    obtain ⟨t, ht, h5⟩ := hA _ (hin a ha) _ (hin b hb) (by nlinarith : u + (w-u)*a < u + (w-u)*b)
    refine ⟨(t - u) / (w - u), ⟨(le_div_iff₀ hd).2 (by linarith [ht.1]), (div_le_iff₀ hd).2 (by linarith [ht.2])⟩, ?_⟩
    show A.run (u + (w - u) * ((t - u) / (w - u))) ≠ _
    rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel]; exact h5
  obtain ⟨e, he⟩ := same_clock (cont_chart tB hf) ((cont A).comp (by fun_prop)).continuousOn (nc_chart hB hf) n1 h2.symm
  refine ⟨fun t => ⟨u + (w - u) * (e t : I), hin _ (e t).2⟩, fun a b hab => ?_, ?_, fun t => (he t).symm, fun t ht => ?_⟩
  · have h5 : ((e a : I) : ℝ) < e b := e.strictMono hab
    have hd : 0 < w - u := sub_pos.2 hlt
    show u + (w - u) * ((e a : I) : ℝ) < u + (w - u) * ((e b : I) : ℝ)
    nlinarith
  · have : Continuous fun t => ((e t : I) : ℝ) := continuous_subtype_val.comp e.continuous
    exact (continuous_const.add (continuous_const.mul this)).subtype_mk _
  · have h5 : (t : ℝ) ∈ A.inRegion U := ⟨t.2, ht⟩
    have hd : 0 < w - u := sub_pos.2 hlt
    have a1 : u ≤ t := csInf_le bb h5
    have a2 : (t : ℝ) ≤ w := le_csSup ba h5
    have h6 : ((t : ℝ) - u) / (w - u) ∈ I := ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩
    refine ⟨e.symm ⟨_, h6⟩, Subtype.ext ?_⟩
    show u + (w - u) * ((e (e.symm ⟨_, h6⟩) : I) : ℝ) = t
    rw [OrderIso.apply_symm_apply]
    show u + (w - u) * (((t : ℝ) - u) / (w - u)) = t
    rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel]

theorem block_clock (hA : N36_2Fin.Sparse A) (hB : N36_2Fin.Sparse B) (tB : B.trace = closure half) (hf : Extended f half U)
    (h1 : A.singleBlock U) (h2 : A.inBlock U = B.map f) :
    ∃ ι : I → I, StrictMono ι ∧ Continuous ι ∧ (∀ t, A.run (ι t) = f (B.run t)) ∧ ∀ t : I, A.run t ∈ U → ∃ s, ι s = t :=
  block_clock0 (nc_of_sparse hA) hB tB hf h1 h2

/-- Almost every point of the image of a chart. -/
theorem ae_fwd1 {φ : ℂ → ℂ} (h : Crd φ) {p : ℂ → Prop} (hp : ∀ᵐ z ∂HA, p (φ z)) : ∀ᵐ v ∂HA, v ∈ φ '' H → p v := by
  rw [ae_restrict_iff' openH.measurableSet] at hp ⊢
  have h2 := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero (volume : Measure ℂ)
    ((h.diff.restrictScalars ℝ).mono (s := {z | ¬ (z ∈ H → p (φ z))}) fun z hz => by
      by_contra h'; exact hz fun h3 => absurd h3 h') hp
  refine measure_mono_null (fun v hv => ?_) h2
  simp only [mem_compl_iff, mem_ofPred_eq, not_forall] at hv
  obtain ⟨-, ⟨z, hz, rfl⟩, h3⟩ := hv
  exact ⟨z, fun h4 => h3 (h4 hz), rfl⟩

end IGBlueprint.Lib.N49_2Fin
