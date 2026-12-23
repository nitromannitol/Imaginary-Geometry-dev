import IGBlueprint.Lib.N37_4FinTipSam
import IGBlueprint.Lib.N37_4FinGrpMst
import IGBlueprint.Lib.N37_2FinIdx
import IGBlueprint.Lib.N30_2FinB1

/-!
# Node 37.4: the curve of the ray up to a time determines its record

`ae_pas_can`: the stages of the second ray are passive. `ae_idx`: for almost every first ray, one family of functions reads the integer of the
second ray from its shape at early rational times. `trunc_shift`: two rays with the same curve up to `T` and `T'` have `T = T'`, and their
records up to this time differ by one integer. `sample_of_front`: this integer is zero.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N25_6Fin IGBlueprint.Lib.N62_7Fin IGBlueprint.Lib.N22_1Fin
open IGBlueprint.Lib.N28_2Fin (Fine low_alive isOpen_alive)
open IGBlueprint.Lib.N25_1Fin (Rg)
open IGBlueprint.Lib.N30_2Meas (idxv evalU)
open IGBlueprint.Lib.N37_2Fin (Nm)

variable {p : Seed} {U : Window} {θ : Fin 2 → ℝ} {m : ℂ → ℝ} {Q : Measure (Spc U)}

/-- Passive stages. -/
def Psv (U : Window) (q : Ray) : Prop := ∀ n, (q n).passiveTo (Ray.endTime U q n)

/-- **The second ray is passive.** -/
theorem ae_pas_can (hd : (can U p θ).valid Q m) : ∀ᵐ z ∂Q, Psv U z.2.1 := by
  have hs := N37_2Fin.samples_sv hd
  have hp := hs.1
  have hU := N37_2Fin.ne_top hd
  obtain ⟨hz, h1, h2⟩ := hs.2.2.2.2.2.2.1 1
  have h3 := (ite_eq_right hU ▸ h2 : HasLawOn Q _ _)
  have hD : properData (around (N37_2Fin.sv (can U p θ) m).b.U ((N37_2Fin.sv (can U p θ) m).z 1))
      (fun w => (N37_2Fin.sv (can U p θ) m).b.m (w + (N37_2Fin.sv (can U p θ) m).z 1) + (N37_2Fin.sv (can U p θ) m).θ 1 * (N37_2Fin.sv (can U p θ) m).p.σ) := by
    rcases N25_1Fin.bg_cases hs.2.2.2.1 with ⟨hU', U', m', he, k1, k2, k3⟩ | ⟨h, -⟩
    · have e1 : U = U' := congrArg Background.U he
      subst e1
      have e2 : m = m' := congrArg Background.m he
      subst e2
      exact N30_2Around.properData_around _ k1 hU k3 k2 hz
    · exact absurd h hU
  have hE := N25_1Fin.exitLaws_of N22_1Fin.n22_1_of hp hD
  have h4 : ∀ᵐ z ∂Q, ∀ n, (z.2.1 n).passiveTo ((z.2.1 n).exitTime (exhauster (around (N37_2Fin.sv (can U p θ) m).b.U ((N37_2Fin.sv (can U p θ) m).z 1)) n)) := by
    refine ae_all_iff.2 fun n => ?_
    have k1 := N30_2FinB1.passive hp hD (hE.ex.1 n).1
    rw [← (hE.max.2.2 n).2] at k1
    have k2 := ae_of_ae_map (hE.max.2.2 n).1 k1
    rw [← h3.2] at k2
    exact ae_of_ae_map h3.1 k2
  rw [N37_2Fin.around_z] at h4
  exact h4

/-! ### The integer -/

/-- The integers of the second ray at early rational times are read by `f` from its shape. -/
def IdxR (U : Window) (a q : Ray) (f : ℚ → Ray → ℤ) : Prop := ∀ s : ℚ, (s : ℝ) ≤ Ray.endTime U a 0 → (s : ℝ) ≤ Ray.endTime U q 0 →
  idxv ((q 0).U s) = f s (Nm s q)

/-- **The integer is read from the shape**, by functions which depend on the first ray only. -/
theorem ae_idx (hd : (can U p θ).valid Q m) : ∃ f : Ray → ℚ → Ray → ℤ, ∀ᵐ z ∂Q, IdxR U z.1 z.2.1 (f z.1) := by
  choose g _ hge using fun s : ℚ => N37_2Fin.pair_read hd (s : ℝ)
  refine ⟨fun a s x => g s [(1, .cut s, false, x), (0, .cut s, false, Nm s a)] + idxv ((a 0).U s), ?_⟩
  filter_upwards [ae_all_iff.2 hge] with z hz s h0 h1
  have h2 := hz s h0 h1
  change g s [(1, .cut s, false, Nm s z.2.1), (0, .cut s, false, Nm s z.1)] = idxv ((z.2.1 0).U s) - idxv ((z.1 0).U s) at h2
  show _ = g s [(1, .cut s, false, Nm s z.2.1), (0, .cut s, false, Nm s z.1)] + idxv ((z.1 0).U s)
  rw [h2]; ring

/-! ### Stages -/

variable {q q' : Ray}

/-- **An earlier stage is a later stage up to its exit.** -/
theorem stage_abs (h : N25_6Fin.Walks U q) {i j : ℕ} (hij : i ≤ j) : (q j).absolute (Ray.endTime U q i) = q i := by
  have step : ∀ i, (q (i + 1)).absolute (Ray.endTime U q i) = q i := fun i => by
    set τ := (q (i + 1)).exitTime (exhauster U i)
    have he : (q (i + 1)).absolute τ = q i := (h.cons i).2
    have hτ : Ray.endTime U q i ≤ τ := by
      by_contra! hlt
      have h1 := (h.cons i).1.2.1 τ hlt
      have h2 : ∀ u, (q i).η u = (q (i + 1)).η (min τ u) := fun u => (congrArg (fun a : PlaneRay => a.η u) he).symm
      apply (h.cons i).1.1
      change (q i).η (Ray.endTime U q i) ∈ _
      rw [h2, min_eq_left hlt.le, ← min_self τ, ← h2]
      exact h1
    rw [← absolute_absolute (q (i + 1)) hτ, he]
    exact (h.cons i).1.2.2
  induction j, hij using Nat.le_induction with
  | base => exact (h.cons i).1.2.2
  | succ j hj ih => rw [← absolute_absolute (q (j + 1)) (h.past hj).1, step j, ih]

/-- The stage which contains `T` gives the past in all stages. -/
theorem stage_at (h : N25_6Fin.Walks U q) {T : ℝ} {i j : ℕ} (hi : T ≤ Ray.endTime U q i) (hij : i ≤ j) : (q j).absolute T = (q i).absolute T := by
  rw [← stage_abs h hij, absolute_absolute _ hi]

/-- Exits before `T` agree. -/
theorem exit_agree (hq : Fine U q) (hq' : Fine U q') {T : ℝ} (hA : Agree U q q' T) (n : ℕ) :
    min (Ray.endTime U q n) T = min (Ray.endTime U q' n) T := by
  have key : ∀ {q q' : Ray}, Fine U q → Fine U q' → Agree U q q' T → Ray.endTime U q n < T → Ray.endTime U q' n ≤ Ray.endTime U q n := by
    intro q q' hq hq' hA hlt
    by_contra hn
    have h1 := before_exit hq' (not_le.1 hn)
    rw [← hA.pos _ hlt.le] at h1
    exact at_exit hq h1
  rcases lt_or_ge (Ray.endTime U q n) T with h1 | h1
  · have h2 := key hq hq' hA h1
    rw [le_antisymm h2 (key hq' hq hA.symm (h2.trans_lt h1))]
  · rcases lt_or_ge (Ray.endTime U q' n) T with h2 | h2
    · exact absurd (h1.trans (key hq' hq hA.symm h2)) (not_le.2 h2)
    · rw [min_eq_right h1, min_eq_right h2]

theorem addIndex_absolute (e : PlaneRay) (k : ℤ) (T : ℝ) : (e.addIndex k).absolute T = (e.absolute T).addIndex k := rfl

theorem absolute_comm (e : PlaneRay) (s T : ℝ) : (e.absolute s).absolute T = e.absolute (min s T) := by
  rw [N22_1Fin.absolute_absolute_min, min_comm]

/-- **The curve up to a time determines the record up to one integer.** -/
theorem trunc_shift (hr : Rg p U q) (hr' : Rg p U q') (hq : Fine U q) (hq' : Fine U q') (hP : Psv U q) (hP' : Psv U q') {T T' : ℝ}
    (hT : T ∈ Alive U q) (hT' : T' ∈ Alive U q') (he : Ray.betweenCuts U q none T = Ray.betweenCuts U q' none T') :
    T = T' ∧ ∃ k : ℤ, ∀ n, (q' n).absolute T = ((q n).absolute T).addIndex k := by
  obtain ⟨N, hN, hN'⟩ : ∃ N, T ≤ Ray.endTime U q N ∧ T' ≤ Ray.endTime U q' N := by
    obtain ⟨i, hi⟩ := hT; obtain ⟨j, hj⟩ := hT'
    exact ⟨max i j, hi.trans (hq.walks.past (le_max_left i j)).1, hj.trans (hq'.walks.past (le_max_right i j)).1⟩
  have front : ∀ {q : Ray} {T : ℝ}, Fine U q → T ≤ Ray.endTime U q N → Ray.betweenCuts U q none T = (q N).prefixTo T := fun {q T} hq hN => by
    show ((Ray.atClock (around U 0) q T).prefixTo T).map (translate 0) = _
    rw [map_zero, N25_6Fin.around_zero]
    unfold PlaneRay.prefixTo
    refine N5_2.ofFun_congr fun x hx => ?_
    by_cases h0 : x ≤ 0
    · rw [ite_eq_left h0, ite_eq_left h0]
    rw [ite_eq_right h0, ite_eq_right h0]
    have hs : T + Real.log x ≤ T := by linarith [log_nonpos' hx.2 (not_le.1 h0)]
    rw [clock_eta hq ⟨N, hN⟩ hs, (hq.walks.read (hs.trans hN)).2]
  rw [front hq hN, front hq' hN'] at he
  have a := hr.adm N
  have a' := hr'.adm N
  obtain ⟨rfl, k, hk⟩ := N26_1Fin.past_unique a.good a'.good (a.geometricTo_le hN) (a'.geometricTo_le hN')
    (N26_1Fin.passiveTo_mono (hP N) hN) (N26_1Fin.passiveTo_mono (hP' N) hN') he
  refine ⟨rfl, k, ?_⟩
  have hNk : (q' N).absolute T = ((q N).absolute T).addIndex k := by
    rw [← addIndex_absolute]
    exact (N22_1Fin.SamePast.absolute_eq hk le_rfl).symm
  have hA : Agree U q q' T := by
    refine ⟨⟨N, hN⟩, ⟨N, hN'⟩, fun u hu => ?_⟩
    rw [(hq.walks.read (hu.trans hN)).2, (hq'.walks.read (hu.trans hN')).2]
    exact hk.η hu
  intro n
  rcases le_total N n with h1 | h1
  · rw [stage_at hq'.walks hN' h1, stage_at hq.walks hN h1, hNk]
  · rw [← stage_abs hq.walks h1, ← stage_abs hq'.walks h1, absolute_comm, absolute_comm, exit_agree hq hq' hA n]
    have e : ∀ e : PlaneRay, e.absolute (min (Ray.endTime U q' n) T) = (e.absolute T).absolute (min (Ray.endTime U q' n) T) := fun e =>
      (absolute_absolute e (min_le_right _ _)).symm
    rw [e, e (q N), hNk, addIndex_absolute]

theorem idxv_addIndex (e : PlaneRay) (k : ℤ) (s : ℝ) : idxv ((e.addIndex k).U s) = idxv (e.U s) + k := by
  show ⌊(e.U s + k * fullTurn - fracTurn (e.U s + k * fullTurn)) / fullTurn + 1 / 2⌋ = _
  have h : fullTurn ≠ 0 := by unfold fullTurn; positivity
  rw [N30_2Meas.fracTurn_add_int, show (e.U s + k * fullTurn - fracTurn (e.U s)) / fullTurn + 1 / 2 =
    ((e.U s - fracTurn (e.U s)) / fullTurn + 1 / 2) + (k : ℝ) by field_simp; ring, Int.floor_add_intCast]
  rfl

/-- **The curve up to a time determines the record**, if the integers are read by the same functions. -/
theorem sample_of_front {a : Ray} {f : ℚ → Ray → ℤ} (hr : Rg p U q) (hr' : Rg p U q') (hq : Fine U q) (hq' : Fine U q') (hP : Psv U q)
    (hP' : Psv U q') (hI : IdxR U a q f) (hI' : IdxR U a q' f) {T T' : ℝ} (hT : T ∈ Alive U q) (hT' : T' ∈ Alive U q')
    (he : Ray.betweenCuts U q none T = Ray.betweenCuts U q' none T') : T = T' ∧ (RayCut.cut T).sample q = (RayCut.cut T).sample q' := by
  obtain ⟨rfl, k, hk⟩ := trunc_shift hr hr' hq hq' hP hP' hT hT' he
  refine ⟨rfl, ?_⟩
  obtain ⟨s, hs⟩ := exists_rat_lt (min T (min (Ray.endTime U a 0) (min (Ray.endTime U q 0) (Ray.endTime U q' 0))))
  obtain ⟨s1, s2, s3, s4⟩ : (s : ℝ) < T ∧ (s : ℝ) < Ray.endTime U a 0 ∧ (s : ℝ) < Ray.endTime U q 0 ∧ (s : ℝ) < Ray.endTime U q' 0 := by
    simpa only [lt_min_iff] using hs
  have h0 : ∀ n, (q' n).absolute s = ((q n).absolute s).addIndex k := fun n => by
    rw [← absolute_absolute (q' n) s1.le, hk n, addIndex_absolute, absolute_absolute _ s1.le]
  have hu : idxv ((q' 0).U s) = idxv ((q 0).U s) + k := by
    have h1 := congrArg (fun e : PlaneRay => e.U s) (h0 0)
    change (q' 0).U (min s s) = (((q 0).absolute s).addIndex k).U s at h1
    rw [min_self] at h1
    rw [h1, idxv_addIndex]
    show idxv ((q 0).U (min s s)) + k = _
    rw [min_self]
  have hNm : Nm s q' = Nm s q := by
    funext n
    show (onGood (fun e => e.absolute s) (q' n)).addIndex (-idxv (evalU (q' 0, (s : ℝ)))) =
      (onGood (fun e => e.absolute s) (q n)).addIndex (-idxv (evalU (q 0, (s : ℝ))))
    rw [onGood_eq (hr.adm n).good, onGood_eq (hr'.adm n).good, N37_2Fin.evalU_good (hr.adm 0).good, N37_2Fin.evalU_good (hr'.adm 0).good, h0 n,
      hu, N25_1Fin.addIndex_addIndex]
    congr 1; ring
  have h2 := hI s s2.le s3.le
  have h3 := hI' s s2.le s4.le
  rw [hNm, ← h2, hu] at h3
  have hk0 : k = 0 := by linarith
  funext n
  show (q n).absolute T = (q' n).absolute T
  rw [hk n, hk0, N25_1Fin.addIndex_zero']

end IGBlueprint.Lib.N37_4Fin
