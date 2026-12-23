import IGBlueprint.Lib.N35_1PlaneOrder
import IGBlueprint.Lib.N26_1GeometricRead

/-! Node 35.1: the port of two lines of a plane tree is read from the two traced curves, when one
line stays in an open region exhausted by the windows on which the curves are read. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real Classical
namespace IGBlueprint.Lib.N35_1
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N22_1 N25_2 N27_5 LQGMetric InteractingSLE.GFF

/-- Two rays with one tip path and drivers that differ by whole turns have the same logarithm
up to the same turns. -/
theorem tipLog_turns {e e' : PlaneRay} {m : ℤ} (hη : ∀ t, e'.η t = e.η t)
    (hU : ∀ t, e'.U t = e.U t + m*fullTurn) (t : ℝ) :
    e'.tipLog t = deck m (e.tipLog t) := by
  have hηe : e'.η = e.η := funext hη
  have htr : e'.trace t = e.trace t := by
    unfold PlaneRay.trace
    rw [hηe]
  have hinv : e'.inv t = e.inv t := by
    unfold PlaneRay.inv
    rw [htr]
  have hcis : cis (-e'.U t) = cis (-e.U t) := by
    rw [hU t, show -(e.U t + m*fullTurn) = -e.U t + 2*π*((-m : ℤ) : ℝ) by
      unfold fullTurn; push_cast; ring, N21_2.cis_add, N21_2.cis_int, mul_one]
  unfold PlaneRay.tipLog deck
  simp only [hinv, hcis]
  rw [hU t]
  push_cast
  ring

/-- The port of `i` and `j` of a tree of exits of plane rays depends only on the two tip paths,
the driver of `j` being free by whole turns. -/
theorem port_of_same (k θ : ℝ) (z : SeedList) (L L' : Tree) (i j : ℕ) (a a' b b' : PlaneRay)
    (hLa : ∀ n, L i n = a.exitRay (exhauster ⊤ n))
    (hLa' : ∀ n, L' i n = a'.exitRay (exhauster ⊤ n))
    (hLb : ∀ n, L j n = b.exitRay (exhauster ⊤ n))
    (hLb' : ∀ n, L' j n = b'.exitRay (exhauster ⊤ n))
    (ha : ∀ t, a'.η t = a.η t) (m : ℤ) (hb : ∀ t, b'.η t = b.η t)
    (hU : ∀ t, b'.U t = b.U t + m*fullTurn) :
    port k θ z L' i j = port k θ z L i j := by
  have haη : a'.η = a.η := funext ha
  have hbη : b'.η = b.η := funext hb
  have htime : ∀ (e e' : PlaneRay), e'.η = e.η → ∀ V : Window, e'.exitTime V = e.exitTime V := by
    intro e e' h V
    unfold PlaneRay.exitTime
    rw [h]
  refine port_turn k θ z L L' i j m ?_ ?_
  · unfold branches planeBranch Ray.limitPath
    have hgeo : Ray.geometry ⊤ (z i) (L' i) = Ray.geometry ⊤ (z i) (L i) := by
      funext n
      unfold Ray.geometry Ray.code
      rw [around_top, hLa, hLa']
      have : (a'.exitRay (exhauster ⊤ n)).exitPath (exhauster ⊤ n)
          = (a.exitRay (exhauster ⊤ n)).exitPath (exhauster ⊤ n) := by
        have h1 : (a'.exitRay (exhauster ⊤ n)).η = (a.exitRay (exhauster ⊤ n)).η := by
          change a'.η ∘ min (a'.exitTime _) = a.η ∘ min (a.exitTime _)
          rw [htime a a' haη, haη]
        unfold PlaneRay.exitPath PlaneRay.prefixTo
        rw [htime _ _ h1, h1]
      rw [this]
    rw [hgeo]
  · intro t
    have hend : ∀ n, Ray.endTime ⊤ (L' j) n = Ray.endTime ⊤ (L j) n := by
      intro n
      unfold Ray.endTime
      rw [hLb, hLb']
      apply htime
      change b'.η ∘ min (b'.exitTime _) = b.η ∘ min (b.exitTime _)
      rw [htime b b' hbη, hbη]
    unfold Ray.logPath Ray.atClock
    simp only [hend]
    set n := sInf {n | t ≤ Ray.endTime ⊤ (L j) n}
    rw [hLb, hLb']
    refine tipLog_turns (fun s => ?_) (fun s => ?_) t
    · change b'.η (min (b'.exitTime _) (min t s)) = b.η (min (b.exitTime _) (min t s))
      rw [htime b b' hbη, hbη]
    · change b'.U (min (b'.exitTime _) (min t s)) = b.U (min (b.exitTime _) (min t s)) + _
      rw [htime b b' hbη, hU]

/-- Two canonical rays with equal exit paths on windows which exhaust the whole tip path of the
first have one tip path, and drivers which differ by whole turns. -/
theorem same_of_exitPaths {e e' : PlaneRay} (hc : e ∈ planeCont) (hc' : e' ∈ planeCont)
    (hcan : ∀ T, e.canonicalTo T) (hcan' : ∀ T, e'.canonicalTo T) (V : ℕ → Window)
    (hstay : ∀ t, ∃ k, t ≤ e.exitTime (V k))
    (heq : ∀ k, e.exitPath (V k) = e'.exitPath (V k)) :
    (∀ t, e'.η t = e.η t) ∧ ∃ m : ℤ, ∀ t, e'.U t = e.U t + m*fullTurn := by
  have key : ∀ k, e.exitTime (V k) = e'.exitTime (V k) ∧
      e.noLift (e.exitTime (V k)) = e'.noLift (e'.exitTime (V k)) := fun k =>
    N26_1.prefixTo_inj_noLift hc hc' (hcan _).1 (hcan' _).1 (hcan _).2 (hcan' _).2 (heq k)
  have hat : ∀ k, ∀ u ≤ e.exitTime (V k), e'.η u = e.η u ∧
      e'.U u - e.U u = e'.U (e.exitTime (V k)) - e.U (e.exitTime (V k)) ∧
      ∃ m : ℤ, e'.U (e.exitTime (V k)) - e.U (e.exitTime (V k)) = m*fullTurn := by
    intro k u hu
    obtain ⟨hs, hn⟩ := key k
    rw [← hs] at hn
    set s := e.exitTime (V k)
    have hη := congrArg (fun r : PlaneRay => r.η u) hn
    have hUu := congrArg (fun r : PlaneRay => r.U u) hn
    have hUs := congrArg (fun r : PlaneRay => r.U s) hn
    change e.η (min s u) = e'.η (min s u) at hη
    change fracTurn (e.U s) + (e.U (min u s) - e.U s)
      = fracTurn (e'.U s) + (e'.U (min u s) - e'.U s) at hUu
    change fracTurn (e.U s) + (e.U (min s s) - e.U s)
      = fracTurn (e'.U s) + (e'.U (min s s) - e'.U s) at hUs
    rw [min_eq_right hu] at hη
    rw [min_eq_left hu] at hUu
    rw [min_self, sub_self, sub_self, add_zero, add_zero] at hUs
    refine ⟨hη.symm, by linarith, ?_⟩
    have h1 : cis (e.U s) = cis (e'.U s) := by
      have hf : ∀ w, cis (fracTurn w) = cis w := by
        intro w
        unfold fracTurn cis
        have := Complex.norm_mul_exp_arg_mul_I (Complex.exp (w * Complex.I))
        rw [Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, one_mul] at this
        exact this
      rw [← hf (e.U s), ← hf (e'.U s), hUs]
    unfold cis at h1
    obtain ⟨n, hn'⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1.symm
    refine ⟨n, ?_⟩
    have h2 := congrArg Complex.im hn'
    simp at h2
    unfold fullTurn
    linarith
  have hη : ∀ t, e'.η t = e.η t := by
    intro t
    obtain ⟨k, hk⟩ := hstay t
    exact (hat k t hk).1
  refine ⟨hη, ?_⟩
  obtain ⟨k0, hk0⟩ := hstay 0
  obtain ⟨-, -, m, hm⟩ := hat k0 0 hk0
  refine ⟨m, fun t => ?_⟩
  obtain ⟨k, hk⟩ := hstay t
  -- both times lie below the larger of the two exit times
  rcases le_total (e.exitTime (V k0)) (e.exitTime (V k)) with h | h
  · have h1 := (hat k t hk).2.1
    have h2 := (hat k 0 (hk0.trans h)).2.1
    have h3 := (hat k0 0 hk0).2.1
    linarith
  · have h1 := (hat k0 t (hk.trans h)).2.1
    linarith

end IGBlueprint.Lib.N35_1
