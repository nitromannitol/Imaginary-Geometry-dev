import IGBlueprint.Lib.N72_7FinAboLif
import IGBlueprint.Lib.N72_7FinAbkTwo

/-!
# Node 72.7, `AbkOld`: the order of two points on a path, and the pocket in the disc

`ord`: the order of the first times of two points, read on the visits. `left_of`: a point of the arc `c` in the half-plane is on the boundary of a connected set in the disc, off the path
from `v` to the collision and off the domain at the collision, which comes to a point of the circle between the marks.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Abo

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (T Good lg old)
open IGBlueprint.Lib.N72_3Fin.Lap (gm gm_loop Loop wal)
open IGBlueprint.Lib.N23_1 (radialCoverTip radialCoverInv radialCoverInv_spec)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.RadSew (shiftW)
open IGBlueprint.Lib.N28_1Fin (allGen_shift)
open IGBlueprint.Lib.N62_7Fin (Clk)
open IGBlueprint.Lib.N47_2Fin (Whole)

/-- **The order of the first times, read on the visits.** -/
theorem ord {c : Curve} {φ : ℝ → ℝ} (hφ : Clk φ) {G : ℝ → Sph} (hG : ∀ t ∈ Icc (0 : ℝ) 1, c.run (φ t) = G t) {q q' : Sph} (hq : q ∈ c.trace) (hq' : q' ∈ c.trace) :
    c.firstTime {q} ≤ c.firstTime {q'} ↔ ∀ t' ∈ Icc (0 : ℝ) 1, G t' = q' → ∃ t ∈ Icc (0 : ℝ) 1, t ≤ t' ∧ G t = q := by
  have h1 := N47_2Fin.first_run hq
  have h2 := N47_2Fin.first_run hq'
  constructor
  · intro h t' ht' e
    obtain ⟨t, ht, et⟩ := hφ.surj (N4_1.firstTime_mem c {q})
    have e1 : G t = q := by rw [← hG t ht, et, h1]
    rcases le_total t t' with h3 | h3
    · exact ⟨t, ht, h3, e1⟩
    · have a1 : c.firstTime {q'} ≤ φ t' := N4_1.firstTime_le (hφ.maps ht') (by rw [hG t' ht', e]; rfl)
      have a2 := hφ.mono ht' ht h3
      have a3 : φ t' = φ t := le_antisymm a2 (by rw [et]; exact h.trans a1)
      exact ⟨t', ht', le_rfl, by rw [← hG t' ht', a3, hG t ht, e1]⟩
  · intro h
    obtain ⟨t', ht', et⟩ := hφ.surj (N4_1.firstTime_mem c {q'})
    obtain ⟨t, ht, h3, e⟩ := h t' ht' (by rw [← hG t' ht', et, h2])
    refine (N4_1.firstTime_le (hφ.maps ht) (by rw [hG t ht, e]; rfl)).trans ?_
    rw [← et]; exact hφ.mono ht ht' h3

variable {p : ConeProfile} {r : Radial} {v : ℝ≥0} {α : ℝ} {W : BankPair}

/-- The angle coordinate, to the sphere. -/
def pe (ζ : ℂ) : Sph := pt (Complex.exp (Complex.I * ζ))

theorem pe_cont : Continuous pe := OnePoint.continuous_coe.comp (Complex.continuous_exp.comp (continuous_const.mul continuous_id))

/-- **The pocket in the disc.** -/
theorem left_of (h : Lt p r v α) (hw : Whole (r.rest v)) (hW : W.encloses (old p r)) (hα : radialCoverInv r.W v α = gm p r 1) (hup : 0 < (gm p r 1).im) :
    ∃ U : Set Sph, IsPreconnected U ∧ U ⊆ disc \ ((r.rest v).arc (T p r - v)).trace ∧ Disjoint U (pt '' (r.rest v).dom (T p r - v)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ w : ℂ, 0 < w.im → radialCoverInv r.W v w = wal W .left s → pe w ∈ closure U) ∧
      ∃ θ ∈ Ioo (r.W v) α, cpt θ ∈ closure U ∧ cpt θ ∉ ((r.rest v).arc (T p r - v)).trace ∧ cpt θ ∉ closure (pt '' (r.rest v).dom (T p r - v)) := by
  have hA := h.gen
  have hg := h.good
  have hT : (0 : ℝ) < T p r := hg.sound.pos
  have hA' : AllGen (shiftW r.W v) := allGen_shift hA v
  have hvτ : v + (T p r - v) = T p r := add_tsub_cancel_of_le h.lt.le
  obtain ⟨s1, s2, -, s4, s5, s6, -⟩ := radialCoverInv_spec hA.cont (hA.gen0 v)
  obtain ⟨R, hRE, hRc, hRo, hRw, θ, hθ, ρ, hρ, hθ0, hθR⟩ := picture h hW hα hup
  have oH : IsOpen QuantumZipper.H := isOpen_lt continuous_const Complex.continuous_im
  have htr : ((r.rest v).arc (T p r - v)).trace = pt '' (radialTip (shiftW r.W v) '' Icc 0 (T p r - v)) := hw.arc_trace _
  set R' := GG r v '' R with hR'
  have cR' : IsPreconnected R' := hRc.image _ ((gg_cont hA).mono hRE)
  have memR' : ∀ ζ ∈ R', 0 < ζ.im ∧ radialCoverInv r.W v ζ ∈ R := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨a1, a2⟩ := gg_right hA (hRE hz)
    exact ⟨a1, by rw [a2]; exact hz⟩
  have inR' : ∀ ζ : ℂ, 0 < ζ.im → radialCoverInv r.W v ζ ∈ R → ζ ∈ R' := fun ζ h1 h2 => ⟨_, h2, gg_left hA h1⟩
  have cis_cl : cis θ ∉ closure (radialDomain (shiftW r.W v) (T p r - v)) := h.span_out hθ
  have hcl : cpt θ ∉ closure (pt '' (r.rest v).dom (T p r - v)) := fun hc => by
    refine cis_cl ?_
    have h1 : cis θ ∈ (pt : ℂ → Sph) ⁻¹' closure (pt '' radialDomain (shiftW r.W v) (T p r - v)) := hc
    rwa [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image]
  -- the points off the path
  have off : ∀ ζ ∈ R', Complex.exp (Complex.I * ζ) ∈ D \ radialTip (shiftW r.W v) '' Icc 0 (T p r - v) := fun ζ hζ => by
    obtain ⟨a1, a2⟩ := memR' ζ hζ
    refine ⟨exp_D.2 a1, ?_⟩
    rintro ⟨u, hu, e⟩
    have e1 : Complex.exp (Complex.I * radialCoverInv r.W v ζ) = r.tip (v + u) := by
      rw [s6 ζ a1.le, ← e]; exact h.step.symm
    have hut : v + u ≤ T p r := by rw [← hvτ]; exact add_le_add_right hu.2 v
    obtain ⟨t, ht, n, e2⟩ := tt_of hg hut e1.symm
    rw [div_self hT.ne'] at ht
    exact hRo _ a2 t ht n e2
  have clR : ∀ w ∈ closure R', pe w ∈ closure (pe '' R') := fun w hw => pe_cont.continuousAt.continuousWithinAt.mem_closure_image hw
  have hθc : cpt θ ∈ closure (pe '' R') := by
    have h1 : (θ : ℂ) ∈ closure R' := by
      have h2 := s1 (θ : ℂ) (by simp)
      obtain ⟨δ, hδ, h3⟩ := Metric.mem_nhdsWithin_iff.1 (h2 (ball_mem_nhds _ hρ))
      refine Metric.mem_closure_iff.2 fun ε hε => ?_
      have hm : 0 < min δ ε / 2 := half_pos (lt_min hδ hε)
      have hd : dist ((θ : ℂ) + ((min δ ε / 2 : ℝ) : ℂ) * Complex.I) θ = min δ ε / 2 := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm]
      have him : 0 < ((θ : ℂ) + ((min δ ε / 2 : ℝ) : ℂ) * Complex.I).im := by
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]; exact hm
      refine ⟨_, inR' _ him (hθR ⟨h3 ⟨?_, him.le⟩, s4 him⟩), ?_⟩
      · rw [mem_ball, hd]; linarith [min_le_left δ ε, lt_min hδ hε]
      · rw [dist_comm, hd]; linarith [min_le_right δ ε, lt_min hδ hε]
    have h2 := clR _ h1
    unfold pe at h2 ⊢
    rwa [N64_1Fin.cis_I] at h2
  have cU : IsPreconnected ((fun ζ : ℂ => Complex.exp (Complex.I * ζ)) '' R') :=
    cR'.image _ (Complex.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  refine ⟨pe '' R', cR'.image _ pe_cont.continuousOn, ?_, ?_, fun s hs w hw' e => ?_, θ, ⟨h.low.trans hθ.1, hθ.2.trans h.mark⟩, hθc, ?_, hcl⟩
  · rintro _ ⟨ζ, hζ, rfl⟩
    obtain ⟨a1, a2⟩ := off ζ hζ
    refine ⟨⟨_, a1, rfl⟩, ?_⟩
    rw [htr]
    rintro ⟨z, hz, e⟩
    exact a2 (OnePoint.coe_injective e ▸ hz)
  · refine disjoint_left.2 ?_
    rintro _ ⟨ζ, hζ, rfl⟩ ⟨z, hz, e⟩
    have e1 : z = Complex.exp (Complex.I * ζ) := OnePoint.coe_injective e
    have hz' : Complex.exp (Complex.I * ζ) ∈ radialDomain (shiftW r.W v) (T p r - v) := e1 ▸ hz
    have h1 : (fun ζ : ℂ => Complex.exp (Complex.I * ζ)) '' R' ⊆ radialDomain (shiftW r.W v) (T p r - v) := by
      rw [(hA'.gen0 (T p r - v)).2.2.2.2.2] at hz' ⊢
      rw [connectedComponentIn_eq hz']
      exact cU.subset_connectedComponentIn ⟨ζ, hζ, rfl⟩ (by rintro _ ⟨ξ, hξ, rfl⟩; exact off ξ hξ)
    refine hcl (closure_mono ?_ hθc)
    rintro _ ⟨ξ, hξ, rfl⟩
    exact ⟨_, h1 ⟨ξ, hξ, rfl⟩, rfl⟩
  · refine clR _ (mem_closure_iff.2 fun N hN hwN => ?_)
    have h4 := N24_3Fin.isOpen_image (hN.inter oH) (s2.mono inter_subset_right) (s5.mono inter_subset_right)
    obtain ⟨_, ⟨ξ, hξ, rfl⟩, hz⟩ := hRw s hs _ (by rw [ee_image hA]; exact image_mono inter_subset_right) h4 ⟨w, ⟨hwN, hw'⟩, e⟩
    exact ⟨ξ, hξ.1, inR' ξ hξ.2 hz⟩
  · rw [htr]
    rintro ⟨_, ⟨u, hu, rfl⟩, e⟩
    exact h.no_touch hu.2 ⟨hθ.1, hθ.2.trans h.mark⟩ (OnePoint.coe_injective e)

end IGBlueprint.Lib.N72_7Fin.Abo
