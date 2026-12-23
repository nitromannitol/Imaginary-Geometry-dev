import IGBlueprint.Lib.N28_2FinPerDef
import IGBlueprint.Lib.N28_2P4Stage
import IGBlueprint.Lib.N28_2FinRay
import IGBlueprint.Lib.N23_1Final
import IGBlueprint.S28Loops

/-!
# Node 28.2, piece P4: the loops of the conical ray

Node 28.1 speaks about the whole-plane ray. Its loops pass to every ray of a sheet: `ae_stages`
gives the statement `Stage` for the ray up to each of its exits, because the path up to an exit is
absolutely continuous with respect to the stopped whole-plane path. `ae_ladder` reads the loops in
the passage of the ray: before every live time a first loop closes, after fresh times, and the
next loops follow one another up to any later live time; between two closings the ray only touches
the last loop from outside, in the direction in which the loop was drawn.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal
open IGBlueprint IGBlueprint.Lib.N28_2FinPer

namespace IGBlueprint.Lib.N28_2P4

open IGBlueprint.Lib.N28_2Fin (Fine fresh_of ae_fine low_alive)
open IGBlueprint.Lib.N25_6Fin (Alive)

/-! ### The loops up to every exit -/

theorem ae_stage_plane {p : Seed} (hp : p.good) (hq : p.q < 4) (hc : p.ρ < avoid p.q) :
    ∀ᵐ e ∂p.rayLaw, ∀ E, Stage e.η E := by
  obtain ⟨⟨Z, hZ, h1⟩, h2⟩ := IGBlueprint.n28_1 p hp hq hc
  filter_upwards [N28_1Fin.ae_goodPlane hp hq, h1, ae_all_iff.2 fun n => (h2 (Z n) (hZ n)).1] with e a1 a2 a3
  exact fun E => stage_of_plane a1 a2.2 a2.1 (fun n => a3 n (by
    obtain ⟨-, u, -, hu, -⟩ := a2.1 n
    exact ⟨u, hu⟩)) E

/-- The stopped whole-plane path. -/
theorem stage_exitRay {e : PlaneRay} {V : Window} (hc : Continuous e.η) (h0 : Tendsto e.η atBot (𝓝 0))
    (hV : 0 ∈ points V) (h : ∀ E, Stage e.η E) : Stage (e.exitRay V).η ((e.exitRay V).exitTime V) := by
  rw [N23_1Fin.exitTime_exitRay hc h0 hV]
  refine (h _).congr fun t ht => ?_
  change e.η (min (e.exitTime V) t) = e.η t
  rw [min_eq_right ht]

theorem exitTime_congr {e e' : PlaneRay} {V : Window} (h : e.η = e'.η) : e.exitTime V = e'.exitTime V := by
  unfold PlaneRay.exitTime
  rw [h]

/-- The path in a proper domain up to its exit. -/
theorem ae_stage_exit {p : Seed} (hp : p.good) (hq : p.q < 4) (hc : p.ρ < avoid p.q) {U V : Window} {m : ℂ → ℝ}
    (hU : properData U m) (hV : exitWindow V U) :
    ∀ᵐ x ∂exitJoint p m V U, Stage x.1.η (x.1.exitTime V) := by
  have hJ : ExitPrescription p m V (exitJoint p m V U) :=
    Classical.epsilon_spec ((N22_1Fin.n22_1_of p U m hp hU).1 V hV).1.exists
  have hm : Measurable fun x : ExitPair U => x.1.η :=
    (measurable_pi_iff.2 N24_5.measurable_rayη).comp measurable_fst
  have hL := N24_5.planeLaw_rayLaw hp
  have := hL.1
  have hgood : ∀ᵐ e ∂p.rayLaw, e ∈ N24_5.Good := by
    filter_upwards [hL.2.1] with e he
    exact ⟨N24_5.continuous_U_of_generated he.1, N24_5.continuous_η_of_generated he.1, he.2.1⟩
  filter_upwards [N23_1Fin.ae_exists_stopped hgood V hm.aemeasurable
    (hJ.2.1.mono fun x hx => N23_1Fin.continuous_path_of_stopped hx.1 hx.2.1.1)
    (N22_1Fin.exit_tilt p U V m hp hq hU hV) (hL.2.1.and (ae_stage_plane hp hq hc))] with x hx
  obtain ⟨e, heg, ⟨he, ho⟩, hex⟩ := hx
  have h := stage_exitRay heg.2.1 (he.1 0).1 hV.1 ho
  rwa [exitTime_congr (V := V) hex, hex] at h

/-- **A sampled ray has the loops of node 28.1 up to every exit.** -/
theorem ae_stages {Ω : Type} [MeasurableSpace Ω] {b : Background} {p : Seed} (hp : p.good) (hq : p.q < 4)
    (hc : p.ρ < avoid p.q) (hb : b.fits p) {P : Measure Ω} {z : ℂ} {θ : ℝ} {h : Ω → Fld b.U} {γ : Ω → Ray}
    (hs : RaySample b p P z θ h γ) :
    ∀ᵐ x ∂P, ∀ n, Stage (γ x n).η (Ray.endTime (around b.U z) (γ x) n) := by
  obtain ⟨hz, -, hs⟩ := hs
  rcases N25_1Fin.bg_cases hb with ⟨hU, U, m, rfl, h1, h2, h3⟩ | ⟨hU, rfl⟩
  · have hs' : HasLawOn P (fun x => (γ x, moveField (around U z) z (θ * p.σ) (h x)))
        (maximal p (around U z) fun w => m (w + z) + θ * p.σ) := by
      have hs' := (ite_eq_right hU ▸ hs : HasLawOn P _ _)
      exact hs'
    have hV := N30_2Around.properData_around (θ * p.σ) h1 hU h3 h2 hz
    have hE := N25_1Fin.exitLaws_of (@N22_1Fin.n22_1_of) hp hV
    have h4 : ∀ᵐ y ∂maximal p (around U z) (fun w => m (w + z) + θ * p.σ), ∀ n,
        Stage (y.1 n).η (Ray.endTime (around U z) y.1 n) := ae_all_iff.2 fun n => by
      have h5 := ae_stage_exit hp hq hc hV (hE.ex.1 n).1
      rw [← (hE.max.2.2 n).2] at h5
      exact ae_of_ae_map (hE.max.2.2 n).1 h5
    rw [← hs'.2] at h4
    exact ae_of_ae_map hs'.1 h4
  · obtain ⟨e, he, hal⟩ := (ite_eq_left hU ▸ hs : ∃ e : Ω → PlaneRay, _)
    have hE := N25_1Fin.entLaws_of (fun p hp => IGBlueprint.n21_2 p hp) hp
    have hfull := hE.full
    have h1 : IsEntrance p (entrance p) :=
      Classical.epsilon_spec (IGBlueprint.n21_2 p hp).2
    have ho : ∀ᵐ y ∂entrance p, ∀ E, Stage y.1.η E := by
      have h2 := ae_stage_plane hp hq hc
      rw [← h1.1.1] at h2
      exact ae_of_ae_map measurable_fst.aemeasurable h2
    rw [← he.2] at hfull ho
    filter_upwards [hal, ae_of_ae_map he.1 hfull, ae_of_ae_map he.1 ho] with x ⟨j, _, hj⟩ hx hx'
    have hr := N25_1Fin.rg_plane (p := p) hx j
    rw [hj, N25_1Fin.around_top hU]
    intro n
    have h0 := (hr.ex.1 n).1.1
    have hcont : Continuous (e x).η := N24_5.continuous_η_of_generated fun T => (hx.can.2 T).1
    have h5 := stage_exitRay hcont (N22_1Fin.Starts.tendsto hx.st) h0 hx'
    exact h5

/-! ### The passage -/

/-- Loops of the ray up to its exits are loops of its passage. -/
theorem ladder_of {U : Window} {γ : Ray} {p : Seed} {θ : ℝ} {m : ℤ} (h : Fine (around U 0) γ)
    (hst : ∀ n, Stage (γ n).η (Ray.endTime (around U 0) γ n)) {r T : ℝ}
    (hT : T ∈ (Passage.fromRay U 0 γ p θ m).I) (hrT : r ≤ T) :
    ∃ (w : ℝ) (n : ℕ) (u c : ℕ → ℝ), c 0 < r ∧ Ladder (Passage.fromRay U 0 γ p θ m) w T n u c := by
  set a := Passage.fromRay U 0 γ p θ m with ha
  have hpos : ∀ {n : ℕ} {t : ℝ}, t ≤ Ray.endTime (around U 0) γ n → a.pos t = (γ n).η t := fun {n t} ht => by
    have ht' : t ∈ Alive (around U 0) γ := ⟨n, ht⟩
    rw [ha, h.pos_eq ht', add_zero, (h.walks.read ht).2]
  have hstage : ∀ n, Stage a.pos (Ray.endTime (around U 0) γ n) := fun n => (hst n).congr fun t ht => hpos ht
  have hearl : ∀ t ∈ a.I, a.earlier t ⊆ past a.pos t := fun t ht => h.earlier_subset ht
  have hlow : ∀ t ∈ a.I, Iic t ⊆ a.I := fun t ht => low_alive ht
  obtain ⟨N, hN⟩ := id hT
  obtain ⟨w, n, u, c, hr, hch⟩ := (hstage N).chain r T hrT hN
  have hcT := hch.mono_time
  have hlow' := hlow T hT
  have hc0 : c 0 ≤ T := hcT 0 (Nat.zero_le _)
  have hu0 : u 0 < c 0 := hch.lt 0 (Nat.zero_le _)
  -- a closing pair is a loop of the passage
  have hloop : ∀ i ≤ n, Loop a (u i) (c i) := fun i hi => by
    have hciT := hcT i hi
    refine ⟨hch.lt i hi, fun x hx => hlow' (hx.2.trans hciT), hch.base i hi, hch.inj i hi, ?_, fun s hs hcs => ?_⟩
    · exact ((hstage N).loop _ _ (hch.lt i hi) (hciT.trans hN) (hch.base i hi)).1.mono_left
        (hearl _ (hlow' hciT))
    · obtain ⟨M, hM⟩ := id hs
      exact ((hstage M).loop _ _ (hch.lt i hi) (hcs.le.trans hM) (hch.base i hi)).2 s hcs.le hM
  -- a simple stretch after a loop
  have hpast : ∀ i ≤ n, ∀ s, c i < s → s ≤ T → InjOn a.pos (Icc (c i) s) → PastLoop a (u i) (c i) s :=
    fun i hi s hs hsT hinj => by
    refine ⟨hloop i hi, hs, hlow' hsT, hinj, ?_, fun x x' hx hxx hx' => ?_⟩
    · exact (hstage N).order _ _ _ (hch.lt i hi) (hsT.trans hN) (hch.base i hi) (hch.inj i hi) hinj
    · obtain ⟨v, hv, h1⟩ := (hstage N).off x x' hxx (hx'.trans (hsT.trans hN))
      refine ⟨v, hv, fun h2 => h1 (mem_insert_of_mem _ (image_mono (fun y hy => ?_) h2))⟩
      exact hy.2.trans hx
  refine ⟨w, n, u, c, hr, hlow' (hch.first.le.trans (hu0.le.trans hc0)), hch.first, fun s hs => ?_, hloop,
    hch.after, fun i hi s hs => ?_, fun s hs => ?_, hch.le⟩
  · obtain ⟨q, h1, h2, h3⟩ := hch.fresh s hs
    have hsI : s ∈ a.I := hlow' (hs.2.le.trans hc0)
    have hqI : q ∈ a.I := hlow s hsI h1.le
    exact fresh_of h.isPath h1 hqI hsI h2 fun h4 => h3 (hearl q hqI h4)
  · exact hpast i hi.le s hs.1 (hs.2.le.trans (hcT (i + 1) hi))
      ((hch.next i hi).mono (Icc_subset_Ico_right hs.2))
  · exact hpast n le_rfl s hs.1 hs.2 (hch.last.mono (Icc_subset_Icc_right hs.2))

theorem ae_ladder {k : ℝ} (hk : flowing k) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {b : Background} {p : Seed} {θ : ℝ} {h : Ω → Fld b.U} {γ : Ω → Ray} {O : Window} {l : Sheet}
    (hp : p.ρ < avoid k) (hr : l.z = 0) (hS : OnSheet P k b p θ h γ O l) :
    ∀ᵐ x ∂P, ∀ m : ℤ, let a := Passage.fromRay b.U l.z (γ x) p θ m
      ∀ r ∈ a.I, ∀ T ∈ a.I, r ≤ T → ∃ (w : ℝ) (n : ℕ) (u c : ℕ → ℝ), c 0 < r ∧ Ladder a w T n u c := by
  obtain ⟨hg, rfl, hb, -, hs, -, -⟩ := hS
  filter_upwards [ae_fine (@N22_1Fin.n22_1_of) (@N23_1Fin.n23_1) hg hk.2 hb hs,
    ae_stages hg hk.2 hp hb hs] with x h1 h2
  intro m a r _ T hT hrT
  revert h1 h2 hT
  simp only [a, hr]
  exact fun h1 h2 hT => ladder_of h1 h2 hT hrT

end IGBlueprint.Lib.N28_2P4
