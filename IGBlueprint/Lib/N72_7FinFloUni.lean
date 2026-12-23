import IGBlueprint.Lib.N72_7FinFloDefs
import IGBlueprint.Lib.N72_7FinFljAsm
import IGBlueprint.Lib.N72_7FinFlmFlo

/-!
# Node 72.7, `OnceStep`: one access

`uniq`: a point of the circle (not the root) which does not cut the past in two has at most one access of a given value: the pocket of two accesses contains a point of the past,
and not the root. `char_acc`: a free point has a characteristic, and its value is the point itself.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N72_7Fin.Flo

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverInv_spec)
open IGBlueprint.Lib.N23_1Fin (AllGen traceSet_disjoint coverStep)
open IGBlueprint.Lib.N47_2Fin (IsChar)
open IGBlueprint.Lib.N72_3Fin (Lap.em Lap.em_cont Lap.em_diff Lap.em_bij)
open IGBlueprint.Lib.N72_7Fin.Flk (pocket)

variable {r : Radial} {W : Angle}

theorem em_val (W : Angle) (t : ℝ≥0) (θ : ℝ) : N72_3Fin.Lap.em W t θ = radialCoverInv W t ((W t + 2 * π * θ : ℝ) : ℂ) := by
  unfold N72_3Fin.Lap.em; push_cast; rfl

/-- **Two accesses with the same value** `β` are equal, if `β` does not cut the past in two. -/
theorem uniq_lt (hA : AllGen r.W) {s : ℝ≥0} {β : ℝ} (hβ : cis β ≠ cis (r.W 0)) (hC : IsPreconnected (r.trace s \ {cis β})) {a b : ℝ} (hab : a < b)
    (ha : radialCoverInv r.W s a = β) (hb : radialCoverInv r.W s b = β) : False := by
  have h2p : (0 : ℝ) < 2 * π := Real.two_pi_pos
  set x := (a - r.W s) / (2 * π) with hx
  set y := (b - r.W s) / (2 * π) with hy
  have ex : N72_3Fin.Lap.em r.W s x = β := by rw [em_val, show r.W s + 2 * π * x = a by rw [hx]; field_simp; ring, ha]
  have ey : N72_3Fin.Lap.em r.W s y = β := by rw [em_val, show r.W s + 2 * π * y = b by rw [hy]; field_simp; ring, hb]
  have hxy : x < y := by rw [hx, hy]; exact div_lt_div_of_pos_right (by linarith) h2p
  obtain ⟨G, hGo, hGb, hGH, hfr, hin⟩ := pocket hA hxy (ex.trans ey.symm)
  rw [ex] at hfr
  have hec : Continuous fun z : ℂ => Complex.exp (Complex.I * z) := by fun_prop
  -- the image of the pocket in the disk
  set V := (fun z : ℂ => Complex.exp (Complex.I * z)) '' G with hV
  have hVo : IsOpen V := by
    have hcd : IsOpenMap fun z : ℂ => Complex.exp (Complex.I * z) :=
      Complex.isOpenMap_exp.comp (Homeomorph.mulLeft₀ Complex.I Complex.I_ne_zero).isOpenMap
    exact hcd _ hGo
  have hVn : ∀ q ∈ V, ‖q‖ < 1 := by
    rintro _ ⟨z, hz, rfl⟩
    show ‖Complex.exp (Complex.I * z)‖ < 1
    rw [Complex.norm_exp, Real.exp_lt_one_iff]
    have := hGH z hz
    simp; exact this
  have hdis : ∀ {z : ℂ}, Complex.exp (Complex.I * z) ∈ radialDomain r.W s → Complex.exp (Complex.I * z) ∉ r.trace s := fun hz hz' =>
    traceSet_disjoint (hA.gen0 s) (Or.inr hz') hz
  -- the past off `β` meets the closure of the image only in the image
  have hcl : ∀ q ∈ r.trace s \ {cis β}, q ∈ closure V → q ∈ V := fun q hq hqc => by
    have h1 : closure V ⊆ (fun z : ℂ => Complex.exp (Complex.I * z)) '' closure G :=
      closure_minimal (image_mono subset_closure) (hGb.isCompact_closure.image hec).isClosed
    obtain ⟨z, hz, rfl⟩ := h1 hqc
    by_cases hzG : z ∈ G
    · exact ⟨z, hzG, rfl⟩
    · rcases hfr z ⟨hz, by rwa [hGo.interior_eq]⟩ with e | e
      · exact (hq.2 (by show Complex.exp _ = _; rw [e, N23_1Fin.cis_eq_exp])).elim
      · exact (hdis e hq.1).elim
  -- a point of the past in the pocket
  obtain ⟨τ, hτ, hne⟩ : ∃ τ ∈ Ioo x y, N72_3Fin.Lap.em r.W s τ ≠ β := by
    by_contra! hno
    exact QuantumZipper.CA.Car.not_forall_eq_const_Ioo (N72_3Fin.Lap.em_diff (T := s) hA) (N72_3Fin.Lap.em_bij hA).injOn (fun _ _ => rfl) (N72_3Fin.Lap.em_cont hA) hxy (β : ℂ) hno
  have h1 := N23_1Fin.real_mem_liftSet hA.cont (hA.gen0 s) hA.tip0.continuousOn (r.W s + 2 * π * τ)
  rw [← em_val] at h1
  have hτG : N72_3Fin.Lap.em r.W s τ ∈ G := by
    by_contra hn
    rcases hfr _ ⟨hin τ hτ, by rwa [hGo.interior_eq]⟩ with e | e
    · exact hne e
    · exact traceSet_disjoint (hA.gen0 s) h1 e
  have hp : Complex.exp (Complex.I * N72_3Fin.Lap.em r.W s τ) ∈ V := ⟨_, hτG, rfl⟩
  have hcn : ∀ c : ℝ, ‖cis c‖ = 1 := fun c => by rw [N23_1Fin.cis_eq_exp, mul_comm]; exact Complex.norm_exp_ofReal_mul_I c
  have hpS : Complex.exp (Complex.I * N72_3Fin.Lap.em r.W s τ) ∈ r.trace s \ {cis β} := by
    refine ⟨?_, fun e => ?_⟩
    · rcases h1 with h1 | h1
      · have := hGH _ hτG; rw [N23_1Fin.exp_mem_circle_iff.1 h1] at this; exact (lt_irrefl _ this).elim
      · exact h1
    · have := hVn _ hp; rw [show _ = cis β from e, hcn] at this; exact lt_irrefl _ this
  have hroot : cis (r.W 0) ∈ r.trace s \ {cis β} := by
    refine ⟨⟨0, ⟨le_rfl, bot_le⟩, ?_⟩, fun e => hβ e.symm⟩
    exact N20_2.radialTip_time_zero (hA.gen0 0)
  have hsub : r.trace s \ {cis β} ⊆ V := by
    intro q hq
    by_contra hqV
    obtain ⟨w, hw1, hw2, hw3⟩ := hC V (closure V)ᶜ hVo isClosed_closure.isOpen_compl (fun z hz => by
      by_cases h : z ∈ closure V
      · exact Or.inl (hcl z hz h)
      · exact Or.inr h) ⟨_, hpS, hp⟩ ⟨q, hq, fun h => hqV (hcl q hq h)⟩
    exact hw3 (subset_closure hw2)
  have := hVn _ (hsub hroot)
  rw [hcn] at this
  exact lt_irrefl _ this

theorem uniq (hA : AllGen r.W) {s : ℝ≥0} {β : ℝ} (hβ : cis β ≠ cis (r.W 0)) (hC : IsPreconnected (r.trace s \ {cis β})) {a b : ℝ}
    (ha : radialCoverInv r.W s a = β) (hb : radialCoverInv r.W s b = β) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · exact (uniq_lt hA hβ hC h ha hb).elim
  · exact h
  · exact (uniq_lt hA hβ hC h hb ha).elim

end IGBlueprint.Lib.N72_7Fin.Flo
