import IGBlueprint.Lib.N25_1Seeds
import IGBlueprint.Lib.RMkGiven

/-! Locality of the schedule record in Node 25.1. On a deterministic window `W`
the compact exits from the component of each seed are conditionally independent
of the field given its restriction to `W`, and the whole record is replayed from
those exits whenever the explored wall lies in `W`. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real Classical
open LQGMetric

namespace IGBlueprint.Lib.N25_1

open N20_0 N22_1

/-! ## Elementary operations on kernel conditional independence -/

section CondIndep
variable {Ω X X' F_loc F_amb : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace X']
  [MeasurableSpace F_loc] [MeasurableSpace F_amb] {P : Measure Ω} {h : Ω → F_amb}
  {L : F_amb → F_loc} {Q : Kernel F_loc F_amb}

theorem condIndep_congr_ae {E E' : Ω → X} (hE : E' =ᵐ[P] E)
    (hI : CondIndepGivenKernel P E h L Q) : CondIndepGivenKernel P E' h L Q := by
  intro f g hf hg
  have e1 : (fun x => f (E' x) * g (h x)) =ᵐ[P] fun x => f (E x) * g (h x) :=
    hE.mono fun x hx => by simp only [hx]
  have e2 : (fun x => f (E' x) * ∫⁻ T, g T ∂Q (L (h x))) =ᵐ[P]
      fun x => f (E x) * ∫⁻ T, g T ∂Q (L (h x)) :=
    hE.mono fun x hx => by simp only [hx]
  rw [lintegral_congr_ae e1, lintegral_congr_ae e2]
  exact hI f g hf hg

theorem condIndep_comp {E : Ω → X} {R : X → X'} (hR : Measurable R)
    (hI : CondIndepGivenKernel P E h L Q) : CondIndepGivenKernel P (fun x => R (E x)) h L Q :=
  fun f g hf hg => hI (fun y => f (R y)) g (hf.comp hR) hg

theorem condIndep_const (hh : Measurable h) (hL : Measurable L) [IsMarkovKernel Q]
    (hG : Given P (L ∘ h) h Q) (c : X) : CondIndepGivenKernel P (fun _ => c) h L Q := by
  intro f g _ hg
  have h1 := setLIntegral_given_kernel hG MeasurableSet.univ hg
  rw [preimage_univ, Measure.restrict_univ] at h1
  have h2 : Measurable fun x => g (h x) := hg.comp hh
  have h3 : Measurable fun x => ∫⁻ T, g T ∂Q (L (h x)) := hg.lintegral_kernel.comp (hL.comp hh)
  rw [lintegral_const_mul _ h2, lintegral_const_mul _ h3]
  exact congrArg (fun r => f c * r) h1

/-- A sequence whose prefixes are all read from its latest term is conditionally independent
as soon as each single term is. -/
theorem condIndep_seq_of_last [IsProbabilityMeasure P] {E : Ω → ℕ → X} (hE : AEMeasurable E P)
    (hh : Measurable h) (hL : Measurable L) [IsMarkovKernel Q] (hG : Given P (L ∘ h) h Q)
    {e : ℕ → Ω → X} {R : (m : ℕ) → X → Fin (m + 1) → X} (hR : ∀ m, Measurable (R m))
    (hI : ∀ m, CondIndepGivenKernel P (e m) h L Q)
    (hlast : ∀ m, ∀ᵐ x ∂P, ∀ j : Fin (m + 1), E x j.1 = R m (e m x) j) :
    CondIndepGivenKernel P E h L Q := by
  refine condIndep_seq_of_prefixes hE hh hL hG fun m => ?_
  cases m with
  | zero =>
    have h0 : (fun x (j : Fin 0) => E x j.1) = fun _ => fun j : Fin 0 => j.elim0 :=
      funext fun x => funext fun j => j.elim0
    rw [h0]
    exact condIndep_const hh hL hG _
  | succ m =>
    refine condIndep_congr_ae ((hlast m).mono fun x hx => ?_) (condIndep_comp (hR m) (hI m))
    funext j
    exact hx j

theorem aemeasurable_of_uncurry {Y : Type} [MeasurableSpace Y] {F : X → X' → Y}
    (hF : Measurable (Function.uncurry F)) {u : Ω → X} {v : Ω → X'} (hu : AEMeasurable u P)
    (hv : AEMeasurable v P) : AEMeasurable (fun x => F (u x) (v x)) P :=
  hF.comp_aemeasurable (hu.prodMk hv)

end CondIndep

/-! ## Compact exits inside a window -/

/-- The integer by which the rays are shifted so that they read the field pinned on `W`. -/
def pinShift (b : Background) (r : ℝ) (W : Window) (T : Fld b.U) : ℤ :=
  if b.U = ⊤ then -⌊(restrictField W T) (unitTest W) / r⌋ else 0

theorem measurable_pinShift (b : Background) (r : ℝ) {W : Window} (hWU : W ≤ b.U) :
    Measurable (pinShift b r W) := by
  by_cases htop : b.U = ⊤
  · have h : pinShift b r W = fun T => -⌊(restrictField W T) (unitTest W) / r⌋ :=
      funext fun T => if_pos htop
    have h1 : Measurable fun T : Fld b.U => (restrictField W T) (unitTest W) :=
      (measurable_distOn_apply (unitTest W)).comp (N25_2.measurable_restrictField hWU)
    rw [h]
    exact (h1.div_const r).floor.neg
  · have h : pinShift b r W = fun _ => 0 := funext fun T => if_neg htop
    rw [h]
    exact measurable_const

theorem measurable_localize {b : Background} (hb : b.valid)
    (hplane : b.U = ⊤ → ∃ r > 0, b.gauge = .turns r) {W : Window} (hWU : W ≤ b.U)
    (hne : (points W).Nonempty) : Measurable (fun T : Fld b.U => b.gauge.localize W T) := by
  by_cases htop : b.U = ⊤
  · obtain ⟨r, hr, hg⟩ := hplane htop
    rw [hg]
    exact (N25_2Pin.measurable_pin_turns hne hr).comp (N25_2.measurable_restrictField hWU)
  · have hg := (hb.resolve_right fun h => htop h.1).2.2.2
    rw [hg]
    exact N25_2.measurable_restrictField hWU

/-- Exits of the stored ray from the exhaustion of the component of `W` at the seed. -/
def localExit (U W : Window) (z₀ : ℂ) (g : Ray) (k : ℕ) : PlaneRay :=
  if z₀ ∈ points W then Ray.stop (around U z₀) (exhauster (aroundComp W z₀) k) g else default

/-- A Borel version of `localExit` for the ray shifted by `K`. -/
def localExitRead (U W : Window) (z₀ : ℂ) (K : ℤ) (g : Ray) (k : ℕ) : PlaneRay :=
  if z₀ ∈ points W then
    (planeContinuous ((planeContinuous (g (sInf {j | insideCompactly
      (exhauster (aroundComp W z₀) k) (exhauster (around U z₀) j)}))).addIndex K)).exitRay
        (exhauster (aroundComp W z₀) k)
  else default

theorem measurable_localExitRead {X : Type} [MeasurableSpace X] (U W : Window) (z₀ : ℂ)
    {K : X → ℤ} (hK : Measurable K) {g : X → Ray} (hg : Measurable g) :
    Measurable fun x => localExitRead U W z₀ (K x) (g x) := by
  refine measurable_pi_iff.2 fun k => ?_
  by_cases hz : z₀ ∈ points W
  · have h1 : ∀ m : ℕ, Measurable fun x => (planeContinuous (g x m)).addIndex (K x) := fun m =>
      (measurable_pi_apply m).comp (measurable_ray_addIndex_cont hg hK)
    simp only [localExitRead, if_pos hz]
    exact (measurable_exitRay_version (exhauster (aroundComp W z₀) k)).comp (h1 _)
  · simp only [localExitRead, if_neg hz]
    exact measurable_const

theorem localExitRead_eq (U W : Window) (z₀ : ℂ) (K : ℤ) {g : Ray} (hc : ∀ m, g m ∈ planeCont) :
    localExitRead U W z₀ K g = localExit U W z₀ (Ray.addIndex g K) := by
  have h1 : ∀ m, planeContinuous ((planeContinuous (g m)).addIndex K) = (g m).addIndex K :=
    fun m => by
      rw [planeContinuous_eq_of_cont (hc m)]
      exact planeContinuous_eq_of_cont (liftRay_cont (hc m) K)
  funext k
  by_cases hz : z₀ ∈ points W
  · simp only [localExitRead, localExit, if_pos hz]
    exact congrArg (fun e : PlaneRay => e.exitRay (exhauster (aroundComp W z₀) k)) (h1 _)
  · simp only [localExitRead, localExit, if_neg hz]

theorem addIndex_zero (g : Ray) : Ray.addIndex g 0 = g := by
  funext m
  have h : (fun s => (g m).U s + ((0 : ℤ) : ℝ) * fullTurn) = (g m).U := funext fun s => by simp
  exact congrArg (fun U => PlaneRay.mk U (g m).X (g m).η) h

theorem localExitData {U W : Window} {z₀ : ℂ} {g : Ray} (hz : z₀ ∈ points W) (hWU : W ≤ U)
    (hV : Exhausts (around U z₀) (exhauster (around U z₀)))
    (hO : Exhausts (aroundComp W z₀) (exhauster (aroundComp W z₀)))
    (hcons : Ray.consistent (exhauster (around U z₀)) g) (hc : ∀ m, g m ∈ planeCont)
    (h0 : ∀ m, Tendsto (g m).η atBot (𝓝 0)) :
    LocalExitData (around U z₀) (aroundComp W z₀) (exhauster (around U z₀))
      (exhauster (aroundComp W z₀)) g (localExit U W z₀ g) := by
  have hsub : points (aroundComp W z₀) ⊆ points (around U z₀) := fun w hw =>
    around_subset hWU z₀ (aroundComp_le W z₀ hw)
  refine ⟨hV, hO, hsub, hcons, hc, h0, fun k => ?_⟩
  obtain ⟨m, hm⟩ := exists_inside_of_exhausts hV hO hsub k
  exact ⟨sInf {j | insideCompactly (exhauster (aroundComp W z₀) k) (exhauster (around U z₀) j)},
    Nat.sInf_mem (s := {j | insideCompactly (exhauster (aroundComp W z₀) k)
      (exhauster (around U z₀) j)}) ⟨m, hm⟩, if_pos hz⟩

/-- An earlier exit is read from any later one. -/
theorem LocalExitData.prefix_eq {U' O' : Window} {V W : ℕ → Window} {g : Ray} {e : ℕ → PlaneRay}
    (D : LocalExitData U' O' V W g e) {j m : ℕ} (hjm : j ≤ m) : e j = (e m).exitRay (W j) := by
  obtain ⟨M, _, hM⟩ := D.exists_inside_ge m 0
  have hsub : points (W j) ⊆ points (W m) := points_mono_of_exhausts D.exO hjm
  have hMj : insideCompactly (W j) (V M) :=
    ⟨(D.exO.1 j).1.2.2.1, (closure_mono hsub).trans hM.2⟩
  have hj : e j = (g M).exitRay (W j) := (D.data hMj).2.1
  have hm : e m = (g M).exitRay (W m) := (D.data hM).2.1
  rw [hj, hm]
  exact (exitRay_nested (D.exO.1 j).1.1 (D.exO.1 m).1.1 hsub (subset_closure.trans hM.2)
    (D.cons M).1 (D.eta_cont M) (D.lim M)).symm

theorem exhausts_aroundComp {W : Window} {z₀ : ℂ} (hz : z₀ ∈ points W) :
    Exhausts (aroundComp W z₀) (exhauster (aroundComp W z₀)) :=
  Classical.epsilon_spec (p := Exhausts (aroundComp W z₀))
    (exists_exhausts (isConnected_aroundComp hz) (zero_mem_aroundComp hz))

/-- Every recorded exit up to level `m` is read from the exit at level `m`. -/
theorem localExitRead_eq_of_last {U W : Window} {z₀ : ℂ} {g : Ray} (hz : z₀ ∈ points W)
    (hWU : W ≤ U) (hV : Exhausts (around U z₀) (exhauster (around U z₀)))
    (hcont : ∀ m, g m ∈ planeCont ∧ Tendsto (g m).η atBot (𝓝 0))
    (hcons : Ray.consistent (exhauster (around U z₀)) g) (K : ℤ) {j m : ℕ} (hjm : j ≤ m) :
    localExitRead U W z₀ K g j =
      (planeContinuous (localExit U W z₀ (Ray.addIndex g K) m)).exitRay
        (exhauster (aroundComp W z₀) j) := by
  have D := localExitData hz hWU hV (exhausts_aroundComp hz) (consistent_addIndex hcons K)
    (fun i => liftRay_cont (hcont i).1 K) (fun i => (hcont i).2)
  obtain ⟨M, _, hM⟩ := D.exists_inside_ge m 0
  rw [planeContinuous_eq_of_cont (D.data hM).1, localExitRead_eq U W z₀ K fun i => (hcont i).1]
  exact D.prefix_eq hjm

/-! ## One label -/

section Label
variable {Ω : Type} [MeasurableSpace Ω] {b : Background} {p : Seed} {P : Measure Ω}
  [IsProbabilityMeasure P] {z₀ : ℂ} {θ : ℝ} {h : Ω → Fld b.U} {γ : Ω → Ray} {W : Window}

theorem condIndep_localExit (h22 : N22_1Hyp) (hp : p.good) (hfits : b.fits p)
    (hh : HasLawOn P h b.law) (hS : RaySample b p P z₀ θ h γ) (hWU : W ≤ b.U)
    (hz : z₀ ∈ points W) (hV : Exhausts (around b.U z₀) (exhauster (around b.U z₀))) (k : ℕ) :
    CondIndepGivenKernel P
      (fun x => localExit b.U W z₀ (Ray.addIndex (γ x) (pinShift b p.r W (hh.1.mk h x))) k)
      (hh.1.mk h) (fun T : Fld b.U => b.gauge.localize W T)
      (condDistrib (hh.1.mk h) ((fun T : Fld b.U => b.gauge.localize W T) ∘ hh.1.mk h) P) := by
  have hO := exhausts_aroundComp hz
  have hin : insideCompactly (exhauster (aroundComp W z₀) k) (around W z₀) :=
    ⟨(hO.1 k).1.2.2.1, (hO.1 k).1.2.2.2.trans (aroundComp_le W z₀)⟩
  have hex : exitWindow (exhauster (aroundComp W z₀) k) (around b.U z₀) :=
    ⟨(hO.1 k).1.1, (hO.1 k).1.2.1, (hO.1 k).1.2.2.1, (hO.1 k).1.2.2.2.trans fun w hw =>
      around_subset hWU z₀ (aroundComp_le W z₀ hw)⟩
  by_cases htop : b.U = ⊤
  · have har : around b.U z₀ = ⊤ := if_pos htop
    rw [har] at hex
    have h1 := (condIndep_single_plane htop (hfits.2.2 htop) hp hh hS hz hin hex).2
    have heq : (fun x => localExit b.U W z₀
        (Ray.addIndex (γ x) (pinShift b p.r W (hh.1.mk h x))) k) =
        fun x => Ray.stop ⊤ (exhauster (aroundComp W z₀) k) (Ray.addIndex (γ x)
          (-⌊(restrictField W (hh.1.mk h x)) (unitTest W) / p.r⌋)) := by
      funext x
      rw [localExit, if_pos hz, pinShift, if_pos htop, har]
    rw [heq]
    exact h1
  · have hg : b.gauge = .absolute := (hfits.1.resolve_right fun h => htop h.1).2.2.2
    have hprop := properData_around hfits.1 hfits.2.1 htop hS.1 (θ * p.σ)
    have h22i := h22 p (around b.U z₀) _ hp hprop
    have hMax : Maximal p (around b.U z₀) (fun w => b.m (w + z₀) + θ * p.σ)
        (exhauster (around b.U z₀))
        (maximal p (around b.U z₀) (fun w => b.m (w + z₀) + θ * p.σ)) := by
      obtain ⟨J, hJ, _⟩ := h22i.2.2.1 (exhauster (around b.U z₀)) hV
      exact Classical.epsilon_spec ⟨J, hJ⟩
    have hPres : ∀ W', exitWindow W' (around b.U z₀) →
        ExitPrescription p (fun w => b.m (w + z₀) + θ * p.σ) W'
          (exitJoint p (fun w => b.m (w + z₀) + θ * p.σ) W' (around b.U z₀)) ∧
        ∀ O', exitWindow O' (around b.U z₀) → insideCompactly W' O' →
          HasLawOn (exitJoint p (fun w => b.m (w + z₀) + θ * p.σ) O' (around b.U z₀))
            (exitRestrict W')
            (exitJoint p (fun w => b.m (w + z₀) + θ * p.σ) W' (around b.U z₀)) := fun W' hW' => by
      obtain ⟨⟨J', hJ', _⟩, _, hRes⟩ := h22i.1 W' hW'
      exact ⟨Classical.epsilon_spec ⟨J', hJ'⟩, fun O' hO' hWO' => (hRes O' hO' hWO').1⟩
    have h1 := (condIndep_single_proper hfits.1 hfits.2.1 htop hh hS hWU hz hin hex hMax hV
      hPres).2
    have heq : (fun x => localExit b.U W z₀
        (Ray.addIndex (γ x) (pinShift b p.r W (hh.1.mk h x))) k) =
        fun x => Ray.stop (around b.U z₀) (exhauster (aroundComp W z₀) k) (γ x) := by
      funext x
      rw [localExit, if_pos hz, pinShift, if_neg htop, addIndex_zero]
    have hL : (fun T : Fld b.U => b.gauge.localize W T) = fun T => restrictField W T := by
      rw [hg]
      rfl
    rw [heq, hL]
    exact h1

/-- All compact exits of one ray, jointly. -/
theorem condIndep_localExits_label (h22 : N22_1Hyp) (hp : p.good) (hfits : b.fits p)
    (hh : HasLawOn P h b.law) (hS : RaySample b p P z₀ θ h γ) (hWU : W ≤ b.U)
    (hL : Measurable (fun T : Fld b.U => b.gauge.localize W T))
    (hV : Exhausts (around b.U z₀) (exhauster (around b.U z₀)))
    (hcont : ∀ᵐ x ∂P, ∀ m, γ x m ∈ planeCont ∧ Tendsto (γ x m).η atBot (𝓝 0))
    (hcons : ∀ᵐ x ∂P, Ray.consistent (exhauster (around b.U z₀)) (γ x)) :
    CondIndepGivenKernel P
      (fun x => localExitRead b.U W z₀ (pinShift b p.r W (hh.1.mk h x)) (γ x))
      (hh.1.mk h) (fun T : Fld b.U => b.gauge.localize W T)
      (condDistrib (hh.1.mk h) ((fun T : Fld b.U => b.gauge.localize W T) ∘ hh.1.mk h) P) := by
  have hhm : Measurable (hh.1.mk h) := hh.1.measurable_mk
  have hG := N21_2.given_condDistrib (P := P) (hL.comp hhm).aemeasurable hhm.aemeasurable
  by_cases hz : z₀ ∈ points W
  · have hread : Measurable (Function.uncurry fun (T : Fld b.U) (r : Ray) =>
        localExitRead b.U W z₀ (pinShift b p.r W T) r) :=
      measurable_localExitRead b.U W z₀ ((measurable_pinShift b p.r hWU).comp measurable_fst)
        measurable_snd
    have hEm := aemeasurable_of_uncurry hread hhm.aemeasurable hS.2.1
    refine condIndep_seq_of_last hEm hhm hL hG
      (R := fun m (e : PlaneRay) (j : Fin (m + 1)) =>
        (planeContinuous e).exitRay (exhauster (aroundComp W z₀) j.1))
      (fun m => measurable_pi_iff.2 fun j =>
        measurable_exitRay_version (exhauster (aroundComp W z₀) j.1))
      (fun m => condIndep_localExit h22 hp hfits hh hS hWU hz hV m) fun m => ?_
    filter_upwards [hcont, hcons] with x hcx hconsx j
    exact localExitRead_eq_of_last hz hWU hV hcx hconsx (pinShift b p.r W (hh.1.mk h x))
      (Nat.lt_succ_iff.1 j.2)
  · refine condIndep_congr_ae (ae_of_all _ fun x => ?_)
      (condIndep_const hhm hL hG fun _ : ℕ => (default : PlaneRay))
    exact funext fun k => if_neg hz

end Label

/-! ## The whole schedule -/

theorem localOn_window {Ω : Type} [MeasurableSpace Ω] {n l : ℕ} {b : Background} {p : Seed}
    {P : Measure Ω} [IsProbabilityMeasure P] {z : Fin n → ℂ} {θ : Fin n → ℝ}
    {h : Ω → Fld b.U} {γ : Ω → Fin n → Ray} {s : Ω → Schedule n l}
    (h22 : N22_1Hyp) (hp : p.good) (hfits : b.fits p) (hh : HasLawOn P h b.law)
    (hSam : ∀ i, RaySample b p P (z i) (θ i) h (fun x => γ x i)) (hInd : IndependentOver P h γ)
    (ha : Schedule.adapted b.U z P γ s .all)
    (hcont : ∀ᵐ x ∂P, ∀ i m, γ x i m ∈ planeCont ∧ Tendsto (γ x i m).η atBot (𝓝 0))
    (hcons : ∀ᵐ x ∂P, ∀ i, Ray.consistent (exhauster (around b.U (z i))) (γ x i))
    (hExh : ∀ i, Exhausts (around b.U (z i)) (exhauster (around b.U (z i)))) (d : Disclosure)
    {W : Window} (hWU : W ≤ b.U) (hne : (points W).Nonempty) :
    LocalOn b P (hh.1.mk h) (fun x => Schedule.record b.U z (γ x) (s x) d)
      (fun x => Schedule.outside b.U z (γ x) (s x)) W := by
  have hγ : AEMeasurable γ P := aemeasurable_pi_iff.2 fun i => (hSam i).2.1
  have hcont' : ∀ᵐ x ∂P, ∀ i m, γ x i m ∈ planeCont := hcont.mono fun x hx i m => (hx i m).1
  have hhm : Measurable (hh.1.mk h) := hh.1.measurable_mk
  have hL : Measurable (fun T : Fld b.U => b.gauge.localize W T) :=
    measurable_localize hfits.1 (fun htop => ⟨p.r, N21_2.seed_r_pos hp, hfits.2.2 htop⟩) hWU hne
  have hG := N21_2.given_condDistrib (P := P) (hL.comp hhm).aemeasurable hhm.aemeasurable
  have hInd' : IndependentOver P (hh.1.mk h) γ := by
    obtain ⟨K, hK, hKi⟩ := hInd
    refine ⟨K, RMk.given_congr hK hh.1.ae_eq_mk EventuallyEq.rfl, ?_⟩
    rw [← Measure.map_congr hh.1.ae_eq_mk]
    exact hKi
  have hread : ∀ i : Fin n, Measurable (Function.uncurry fun (T : Fld b.U) (r : Ray) =>
      localExitRead b.U W (z i) (pinShift b p.r W T) r) := fun i =>
    measurable_localExitRead b.U W (z i) ((measurable_pinShift b p.r hWU).comp measurable_fst)
      measurable_snd
  have hfam := condIndep_family_of_independentOver hhm hL hγ hInd'
    (fun i T r => localExitRead b.U W (z i) (pinShift b p.r W T) r) hread fun i =>
      condIndep_localExits_label h22 hp hfits hh (hSam i) hWU hL (hExh i)
        (hcont.mono fun x hx => hx i) (hcons.mono fun x hx => hx i)
  have hE : CondIndepGivenKernel P
      (fun x i => localExit b.U W (z i) (Ray.addIndex (γ x i) (pinShift b p.r W (hh.1.mk h x))))
      (hh.1.mk h) (fun T : Fld b.U => b.gauge.localize W T)
      (condDistrib (hh.1.mk h) ((fun T : Fld b.U => b.gauge.localize W T) ∘ hh.1.mk h) P) :=
    condIndep_congr_ae (hcont'.mono fun x hx => funext fun i =>
      (localExitRead_eq b.U W (z i) (pinShift b p.r W (hh.1.mk h x)) (hx i)).symm) hfam
  obtain ⟨replay, hm, hae⟩ := exists_measurable_replay_from_local_exits hWU ha hcont hcons hExh
    (fun i hz => exhausts_aroundComp hz) (fun x => pinShift b p.r W (hh.1.mk h x))
    (fun htop x => if_neg htop)
  have hall : LocalOn b P (hh.1.mk h) (fun x => Schedule.record b.U z (γ x) (s x) .all)
      (fun x => Schedule.outside b.U z (γ x) (s x)) W :=
    localOn_of_replay hG hE replay hm hae
  exact localOn_of_recovers hall (recovers_disclosure_of_all
    (aemeasurable_schedule_record hγ ha.1 hcont' .all) ha hcont'
    (hcons.mono fun x hx i => (hx i 0).1) d)

end IGBlueprint.Lib.N25_1
