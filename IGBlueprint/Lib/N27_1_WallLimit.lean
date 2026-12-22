import IGBlueprint.Lib.N27_1_WallPoints

/-! Node 27.1, piece 5f: the landing point of a wall sample read at rational times. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6
open N29_1

namespace Items
namespace WallReadout
variable {k d : ℝ} {e : Side} {R : Reader} {A : Ang} {x : WallSample}

theorem ray_pos (v : Ray) :
    (Passage.ray hWin Complex.I v k 0).pos =
      fun t => Complex.exp (Ray.logPath WallU v t) + Complex.I := by
  funext t
  show Complex.exp (deck 0 (Ray.logPath WallU v t)) + Complex.I = _
  simp [deck]

-- 5f
theorem wallLimit (hk : flowing k) (ht : typical k e d x)
    (hr : correct WallU R) :
    let a := Passage.ray hWin Complex.I x.1 k 0
    (ends R x.1 → Tendsto a.pos (late a.I) (𝓝 (xR R x.1 : ℂ)) ∧
      Ray.lands hWin Complex.I x.1 (realPt (xR R x.1))) ∧
    ∀ z : ℝ, Tendsto a.pos (late a.I) (𝓝 (z : ℂ)) → ends R x.1 ∧ xR R x.1 = z := by
  intro a
  obtain ⟨hu, -, hTl⟩ := wallClock hk ht
  have hT : R.T x.1 = Ray.endTime WallU x.1 := (hr.2.2 x.1 hu).1
  have hmono : StrictMono (Ray.endTime WallU x.1) :=
    strictMono_nat_of_lt_succ fun m => (hu.2.2.1 m).1
  have hJ : IsOpen {t | Ray.live WallU x.1 t} ∧ {t | Ray.live WallU x.1 t}.Nonempty := by
    obtain ⟨h1, h2, -⟩ := hu.1
    exact ⟨h1, h2⟩
  have hI : a.I = {t | Ray.live WallU x.1 t} := rfl
  have hpos : a.pos = fun t => Complex.exp (Ray.logPath WallU x.1 t) + Complex.I := ray_pos x.1
  have hat : ∀ t, Ray.live WallU x.1 t → Ray.atPoint hWin Complex.I x.1 t =
      Complex.exp (Ray.logPath WallU x.1 t) + Complex.I := by
    intro t htl
    obtain ⟨-, -, -, -, -, -, hexp⟩ := hu.1
    have h1 : Complex.exp (Ray.logPath WallU x.1 t) = (Ray.atClock WallU x.1 t).η t := hexp t htl
    rw [h1]
    rfl
  constructor
  · intro he
    have hlim : Tendsto a.pos (late a.I) (𝓝 (xR R x.1 : ℂ)) := by
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      obtain ⟨q, hq0, hq⟩ := exists_rat_btwn hε
      obtain ⟨m, hm⟩ := he q (by exact_mod_cast hq0)
      rw [hI]
      refine (TermIndex.mem_late_iff hJ.2).2
        ⟨Ray.endTime WallU x.1 m, ⟨m, le_rfl⟩, fun t ht' => ?_⟩
      have hmem := closed_of_rat hJ.1 (isOpen_Ioi (a := Ray.endTime WallU x.1 m))
        (contPoint hu) (isClosed_closedBall (x := (xR R x.1 : ℂ)) (ε := (q : ℝ)))
        (fun r hrJ hrO => by
          rw [mem_closedBall, ← pointR_live hr hu hrJ]
          obtain ⟨l, hl⟩ := hrJ
          refine hm r (by rw [hT]; exact hrO) ⟨l+1, ?_⟩
          rw [hT]
          exact lt_of_le_of_lt hl (hmono (Nat.lt_succ_self l))) (t := t) ht'.1 ht'.2
      rw [mem_closedBall] at hmem
      show dist (a.pos t) _ < ε
      rw [hpos]
      exact lt_of_le_of_lt hmem hq
    refine ⟨hlim, fun ε hε => ?_⟩
    have hc : Continuous fun z : ℂ => sdist (pt z) (pt (xR R x.1 : ℂ)) := by
      show Continuous fun z : ℂ => 2 * Real.arcsin (‖z - (xR R x.1 : ℂ)‖ /
        (Real.sqrt (1 + ‖z‖ ^ 2) * Real.sqrt (1 + ‖(xR R x.1 : ℂ)‖ ^ 2)))
      refine continuous_const.mul (Real.continuous_arcsin.comp
        (Continuous.div (by fun_prop) (by fun_prop) fun z => ne_of_gt (by positivity)))
    have h0 := hc.tendsto (xR R x.1 : ℂ)
    rw [Lib.sdist_self] at h0
    have hev : ∀ᶠ t in late a.I, sdist (pt (a.pos t)) (pt (xR R x.1 : ℂ)) < ε :=
      (h0.comp hlim).eventually (eventually_lt_nhds hε)
    rw [hI] at hev
    obtain ⟨s, ⟨i, hi⟩, hsub⟩ := (TermIndex.mem_late_iff hJ.2).1 hev
    refine ⟨i, fun t htl hit => ?_⟩
    have h1 := hsub ⟨htl, lt_of_le_of_lt hi hit⟩
    rw [mem_setOf_eq, hpos] at h1
    rw [hat t htl]
    exact h1
  · intro z hz
    have hxr : xR R x.1 = z := by
      have h2 : Tendsto (fun m => (pointR R x.1 (R.T x.1 m)).re) atTop (𝓝 z) := by
        have h3 := (Complex.continuous_re.tendsto _).comp (hz.comp (hI ▸ hTl))
        rw [Complex.ofReal_re] at h3
        refine h3.congr fun m => ?_
        show (a.pos (Ray.endTime WallU x.1 m)).re = _
        rw [hT, pointR_live hr hu ⟨m, le_rfl⟩, hpos]
      exact h2.limUnder_eq
    refine ⟨fun ε hε => ?_, hxr⟩
    have hev : ∀ᶠ t in late a.I, dist (a.pos t) (z : ℂ) < (ε : ℝ) :=
      hz.eventually (ball_mem_nhds _ (by exact_mod_cast hε))
    rw [hI] at hev
    obtain ⟨s, ⟨i, hi⟩, hsub⟩ := (TermIndex.mem_late_iff hJ.2).1 hev
    refine ⟨i, fun t htm hl => ?_⟩
    obtain ⟨l, hl⟩ := hl
    rw [hT] at htm hl
    have htJ : Ray.live WallU x.1 t := ⟨l, hl.le⟩
    have h1 := hsub ⟨htJ, lt_of_le_of_lt hi htm⟩
    rw [mem_setOf_eq, hpos] at h1
    rw [pointR_live hr hu htJ, hxr]
    exact h1.le

end WallReadout
end Items
end IGBlueprint.Lib.N27_1.Q025
