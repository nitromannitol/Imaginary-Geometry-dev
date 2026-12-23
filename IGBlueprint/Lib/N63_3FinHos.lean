import IGBlueprint.Lib.N63_3FinStw
import IGBlueprint.Lib.N63_3FinHcv
import IGBlueprint.Lib.N63_3FinStv
import IGBlueprint.Lib.N63_3FinCRcv

/-!
# Node 63.3: one clean host, for the completion

`Hos`: what is used about one clean host and one arrival; `hos_host`. `gen_val`, `bnk_val`: the heights of the slit near a genuine point and near a point of
a bank.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit LogLift width_pos nearEnd nearEnd_mem viewed_value)
open IGBlueprint.Lib.N59_2Fin (hf)
open IGBlueprint.Lib.N62_8Fin (Sample Carrier Rigid Reads)
open IGBlueprint.Lib.N63_1Fin (Cvd Rys Pw PairOk)

/-- **One clean host and one arrival.** -/
structure Hos (S : Set Sample) (d : Host) (u : ℂ) (s : Side) : Prop where
  ctx : Ctx d
  lan : Lan S s (arr d u s)
  skp : Skp (arr d u s)
  logl : ∃ T, LogLift (arr d u s).z (arr d u s).stem T
  stem : Cvd (arr d u s).stem d.outC fun i => d.b.arm i s
  cop : ∀ j ≤ (arr d u s).turns, Cvd (nrun (arr d u s) j) (d.outC ∘ nmap (arr d u s) j) fun i => d.b.arm i s
  rys : Rys d
  pair : ∀ i i' s s', PairOk (dual d.K) S d.b.h (Pw d i s) (Pw d i' s')
  rig : Rigid (dual d.K) S
  rea : ∀ p ∈ S, Reads (dual d.K) p.1 p.2.2

/-- What is used of `skp_ae` and `lft_ae`. -/
def Skl (a : Arrival) : Prop := a.regularHit → Skp a ∧ ∃ T, LogLift a.z a.stem T

theorem skl_ae {K : ℝ} (hK : narrow K) {u : ℂ} (hu : u ∈ H) (s : Side) : ∀ᵐ g ∂Word.bare.field K, Skl (Au K u s g) := by
  filter_upwards [skp_ae hK hu s, lft_ae hK hu s] with g h1 h2 hr
  exact ⟨h1 hr, h2 hr⟩

theorem skp_host (I : Inp) {u : ℂ} (hu : u ∈ H) : Every fun d => ∀ s, Skl (arr d u s) := by
  intro K z L R hK hR
  have h : ∀ᵐ g ∂Word.bare.field K, ∀ s, Skl (Au K u s g) := ae_all_iff.2 fun s => skl_ae hK hu s
  have h2 := N63_1Fin.up_ae I.h343 I.h344 hK (Ψ := fun g => ∀ s, Skl (Au K u s g)) h hR
  filter_upwards [h2] with x H i j hc s
  exact H i j hc s

theorem every_and {P Q : Host → Prop} (hP : Every P) (hQ : Every Q) : Every fun d => P d ∧ Q d := by
  intro K z L R hK hR
  filter_upwards [hP K z L R hK hR, hQ K z L R hK hR] with h a b i j hc
  exact ⟨a i j hc, b i j hc⟩

theorem every_mono {P Q : Host → Prop} (hP : Every P) (h : ∀ d, narrow d.K → P d → Q d) : Every Q := by
  intro K z L R hK hR
  filter_upwards [hP K z L R hK hR] with x a i j hc
  exact h _ hK (a i j hc)

theorem hos_host (R25 : N43_2Fin.R25.Repaired25_6) (I : Inp) {u : ℂ} (hu : u ∈ H) :
    ∃ S : ℝ → Set Sample, Every fun d => ∀ s, Hos (S d.K) d u s := by
  obtain ⟨S, hS⟩ := exists_car
  refine ⟨S, ?_⟩
  have h1 := every_and (ctx_host I) (every_and (lan_host R25 I hu (fun K hK => (hS K hK).1)) (skp_host I hu))
  have h2 := every_and (stem_host R25 I hu) (cop_host R25 I hu)
  have h3 := every_and N63_1Fin.rys_host (N63_1Fin.pair_host (S := S) (fun K hK => (hS K hK).1))
  refine every_mono (every_and h1 (every_and h2 h3)) fun d hK H s => ?_
  obtain ⟨⟨a1, a2, a3⟩, ⟨a4, a5⟩, a6, a7⟩ := H
  exact ⟨a1, a2 s, (a3 s (a2 s).hit).1, (a3 s (a2 s).hit).2, a4 s, a5 s, a6, a7, (hS _ hK).2.1, (hS _ hK).2.2⟩

/-! ### The place of the point of the slit -/

section Place

variable {a : Arrival} {j : ℕ} {x : ℝ}

theorem port_far (a : Arrival) : a.port a.chosen.opp = a.port a.chosen - a.chosen.sign*a.width := by
  have e1 : a.width = a.port .right - a.port .left := rfl
  cases a.chosen <;> simp only [Side.opp, Side.sign, e1] <;> ring

/-- The distance to the near corner. -/
theorem vv_off (a : Arrival) (j : ℕ) (x : ℝ) : a.chosen.sign*(vv a j x - a.port a.chosen) =
    if j < a.turns then a.width*(a.chosen.sign*x)/(a.width - a.chosen.sign*x) else a.chosen.sign*x := by
  unfold vv; rw [add_sub_cancel_left]; split_ifs
  · rw [mul_div_assoc']; congr 1; ring
  · rfl

/-- The points of the first part of the chord. -/
theorem vv_near (S : Slit a.stem a.z a.x a.port a.seam) (h : j < a.turns → a.chosen.sign*x < a.width) (h0 : 0 < a.chosen.sign*x) :
    a.chosen.sign*a.port a.chosen < a.chosen.sign*vv a j x := by
  have h1 := vv_off a j x
  have hw := width_pos S
  have h2 : 0 < a.chosen.sign*(vv a j x - a.port a.chosen) := by
    rw [h1]; split_ifs with hj
    · exact div_pos (mul_pos hw h0) (by linarith [h hj])
    · exact h0
  linarith

/-- The points of the last part of the chord. -/
theorem vv_past (S : Slit a.stem a.z a.x a.port a.seam) (hj : j < a.turns) (h : a.width < a.chosen.sign*x) :
    a.chosen.opp.sign*a.port a.chosen.opp < a.chosen.opp.sign*vv a j x := by
  have h1 := vv_off a j x
  have hw := width_pos S
  have hs := sgn_mul a.chosen
  rw [ite_eq_left hj] at h1
  have h2 : a.chosen.sign*(vv a j x - a.port a.chosen) < -a.width := by
    rw [h1, div_lt_iff_of_neg (by linarith)]; nlinarith
  have h3 : a.chosen.opp.sign = -a.chosen.sign := by cases a.chosen <;> simp [Side.opp, Side.sign]
  rw [port_far, h3]
  have h4 : -a.chosen.sign*(a.port a.chosen - a.chosen.sign*a.width) = -a.chosen.sign*a.port a.chosen + a.width := by linear_combination a.width*hs
  rw [h4]; linarith

/-- The points on the other side. -/
theorem vv_in (S : Slit a.stem a.z a.x a.port a.seam) (hj : j < a.turns) (h : a.chosen.sign*x < 0) :
    a.chosen.sign*(vv a j x - a.port a.chosen) ∈ Ioo (-a.width) 0 := by
  have hw := width_pos S
  rw [vv_off a j x, ite_eq_left hj]
  exact ⟨by rw [lt_div_iff₀ (by linarith)]; nlinarith, div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hw h) (by linarith)⟩

theorem mem_ports (S : Slit a.stem a.z a.x a.port a.seam) {v : ℝ} (h : a.chosen.sign*(v - a.port a.chosen) ∈ Icc (-a.width) 0) :
    v ∈ Icc (a.port .left) (a.port .right) := by
  have e1 : a.width = a.port .right - a.port .left := rfl
  obtain ⟨h1, h2⟩ := h
  rw [e1] at h1
  have h3 := S.mid
  cases hc : a.chosen <;> rw [hc] at h1 h2 <;> simp only [Side.sign] at h1 h2 <;> constructor <;> linarith

theorem ports_mem (S : Slit a.stem a.z a.x a.port a.seam) {v : ℝ} (h : v ∈ Icc (a.port .left) (a.port .right)) :
    a.chosen.sign*(v - a.port a.chosen) ∈ Icc (-a.width) 0 := by
  have e1 : a.width = a.port .right - a.port .left := rfl
  obtain ⟨h1, h2⟩ := h
  rw [e1]
  have h3 := S.mid
  cases a.chosen <;> simp only [Side.sign] <;> constructor <;> linarith

/-- The chart is increasing beyond each corner. -/
theorem hf_lt (S : Slit a.stem a.z a.x a.port a.seam) (t : Side) {v v' : ℝ} (hv : t.sign*a.port t < t.sign*v) (hv' : t.sign*a.port t < t.sign*v') (h : v < v') :
    (hf a.stem v).re < (hf a.stem v').re := by
  cases t with
  | left =>
    simp only [Side.sign] at hv hv'
    have := out_mono S .left (v := v') (v' := v) (by simp only [Side.sign]; linarith) (by simp only [Side.sign]; linarith)
    simp only [Side.sign] at this; linarith
  | right =>
    simp only [Side.sign] at hv hv'
    have := out_mono S .right (v := v) (v' := v') (by simp only [Side.sign]; linarith) (by simp only [Side.sign]; linarith)
    simp only [Side.sign] at this; linarith

theorem out_not (t : Side) {v : ℝ} (hv : t.sign*a.port t < t.sign*v) : v ∉ Icc (a.port .left) (a.port .right) := fun h => by
  cases t <;> simp only [Side.sign] at hv <;> linarith [h.1, h.2]

theorem out_side {v : ℝ} (h : v ∉ Icc (a.port .left) (a.port .right)) : ∃ t : Side, t.sign*a.port t < t.sign*v := by
  by_cases h1 : v < a.port .left
  · exact ⟨.left, by simp only [Side.sign]; linarith⟩
  · refine ⟨.right, ?_⟩
    simp only [Side.sign]
    by_contra h2
    exact h ⟨not_lt.1 h1, by linarith⟩

theorem out_open (a : Arrival) (t : Side) {v : ℝ} (hv : t.sign*a.port t < t.sign*v) : ∀ᶠ v' in 𝓝 v, t.sign*a.port t < t.sign*v' :=
  (isOpen_lt continuous_const (by fun_prop : Continuous fun v : ℝ => t.sign*v)).mem_nhds hv

end Place

/-! ### The heights -/

/-- **The height of the slit near a genuine point.** -/
theorem gen_val {K : ℝ} (hK : narrow K) {u : ℂ} (s : Side) (g : HField) (S : let a := Au K u s g; Slit a.stem a.z a.x a.port a.seam) (t e : Side) {v p : ℝ}
    (hv : t.sign*(Au K u s g).port t < t.sign*v) (hp : (Au K u s g).stem.hydroChart (realPt v) = realPt p) (he : 0 < e.sign*p) :
    ∀ᶠ v' in 𝓝 v, (Au K u s g).slitData.value v' = e.sign * (lam (dual K) - 3 * period (dual K) / 4) - s.sign * (period (dual K) / 4) := by
  have h1 : (value ((Au K u s g).stem.hydroChart (realPt v))).re = p := by rw [hp]; exact Complex.ofReal_re p
  have hc : ContinuousAt (fun v' : ℝ => e.sign*(value ((Au K u s g).stem.hydroChart (realPt v'))).re) v :=
    (continuous_const.mul (N62_7Fin.re_cont S)).continuousAt
  have h2 : ∀ᶠ v' in 𝓝 v, 0 < e.sign*(value ((Au K u s g).stem.hydroChart (realPt v'))).re := hc.eventually (lt_mem_nhds (by show 0 < e.sign*(value ((Au K u s g).stem.hydroChart (realPt v))).re; rw [h1]; exact he))
  filter_upwards [h2, out_open _ t hv] with v' h3 h4
  have h5 : v' < (Au K u s g).corners.1 ∨ (Au K u s g).corners.2 < v' := by
    cases t with
    | left => left; simp only [Side.sign] at h4; show v' < (Au K u s g).port .left; linarith
    | right => right; simp only [Side.sign] at h4; show (Au K u s g).port .right < v'; linarith
  show (if _ then _ else _ : ℝ) = _
  rw [ite_eq_left h5]
  exact arr_c hK s e g h3

/-- **The height of the slit near a point of a bank.** -/
theorem bnk_val {a : Arrival} {j : ℕ} (S : Slit a.stem a.z a.x a.port a.seam) (hj : j ≤ a.turns) {v : ℝ} :
    (a.chosen.sign*(v - a.port a.chosen) ∈ Ioo (nearEnd a) 0 →
      ∀ᶠ v' in 𝓝 v, a.slitData.value v' = a.chosen.sign*(-lam a.k - j*period a.k - ((a.turns - j : ℕ) : ℝ)*period a.k)) ∧
    (a.chosen.sign*(v - a.port a.chosen) ∈ Ioo (-a.width) (nearEnd a) →
      ∀ᶠ v' in 𝓝 v, a.slitData.value v' = a.chosen.sign*(lam a.k - (j+1)*period a.k - ((a.turns - j : ℕ) : ℝ)*period a.k)) := by
  have hs := sgn_mul a.chosen
  obtain ⟨h1, h2⟩ := viewed_value S hj
  have hc : Continuous fun v : ℝ => a.chosen.sign*(v - a.port a.chosen) := by fun_prop
  have h3 : ∀ {v' D : ℝ}, ((a.viewedData a.chosen).withHeight (a.tilt j)).value (a.chosen.sign*(v' - a.port a.chosen)) = D →
      a.slitData.value v' = a.chosen.sign*(D - ((a.turns - j : ℕ) : ℝ)*period a.k) := fun {v' D} h => by
    have h4 : a.chosen.sign * a.slitData.value (a.port a.chosen + a.chosen.sign * (a.chosen.sign*(v' - a.port a.chosen))) + ((a.turns - j : ℕ) : ℝ) * period a.k = D := h
    rw [← mul_assoc, hs, one_mul, add_sub_cancel] at h4
    linear_combination a.chosen.sign * h4 - a.slitData.value v' * hs
  exact ⟨fun h => by filter_upwards [(isOpen_Ioo.preimage hc).mem_nhds h] with v' hv' using h3 (h1 _ hv'),
    fun h => by filter_upwards [(isOpen_Ioo.preimage hc).mem_nhds h] with v' hv' using h3 (h2 _ hv')⟩

end IGBlueprint.Lib.N63_3Fin
