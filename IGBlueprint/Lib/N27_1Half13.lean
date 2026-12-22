import IGBlueprint.Lib.N27_1HalfData
import IGBlueprint.Lib.N27_1Lands
import IGBlueprint.Lib.N27_1PrefixMap
import IGBlueprint.Lib.N27_1Law
import IGBlueprint.Lib.N27_1Data
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N17_2
import IGBlueprint.Lib.N17_2Moves
import IGBlueprint.Lib.CurveRepMeasurable

/-! Pieces 4.13 and 4.14 of the first half of node 27.1: the partial matches glue to an ordered
match of the whole prefix, and such a match puts the sample in the wall set. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025.Half

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N27_1 IGBlueprint.Lib.N27_1.Q025 N25_6
  N20_0 N22_1 N21_3

theorem absolute_absolute' (a : PlaneRay) {s t : ℝ} (h : t ≤ s) :
    (a.absolute s).absolute t = a.absolute t := by
  unfold PlaneRay.absolute
  congr 1 <;> funext x <;>
    exact congrArg _ (min_eq_right ((min_le_left _ _).trans h))

/-- Stopped coordinates of a consistent ray have the same absolute history up to the earlier
exit. -/
theorem absolute_of_consistent {V : ℕ → Window} {γ : Ray} (hc : Ray.consistent V γ)
    (hV : ∀ n, points (V n) ⊆ points (V (n+1))) {n m : ℕ} (hnm : n ≤ m) {t : ℝ}
    (ht : t ≤ (γ n).exitTime (V n)) : (γ m).absolute t = (γ n).absolute t := by
  have h : t ≤ (γ m).exitTime (V m) ∧ (γ m).absolute t = (γ n).absolute t := by
    induction m, hnm using Nat.le_induction with
    | base => exact ⟨ht, rfl⟩
    | succ m _ ih =>
      refine ⟨ih.1.trans (exitTime_mono_of_consistent hc hV m), ?_⟩
      have h1 : t ≤ (γ (m+1)).exitTime (V m) := ih.1.trans (step_of_consistent hc m).1
      rw [← ih.2, ← (hc m).2]
      exact (absolute_absolute' _ h1).symm
  exact h.2

variable {k d y : ℝ} {e : Side} {i : ℕ} {s : ℚ} {r : Rec}
    {f : ℂ → ℂ} {a m : ℂ → ℝ} {obs : Window} {I J : Set ℝ}
    {x : WallSample} {c : Curve} {t x' : ℝ}

theorem exhauster_mono (hgood : (Seed.flow k 0 0).good) (n : ℕ) :
    points (exhauster WallU n) ⊆ points (exhauster WallU (n+1)) := by
  have hEx : Exhausts WallU (exhauster WallU) :=
    exhausts_exhauster n22_1 hgood (properData_aroundI 0)
  exact fun w hw => (hEx.1 n).2.2 (subset_closure hw)

theorem atClock_eq {γ : Ray} (hc : Ray.consistent (exhauster WallU) γ)
    (hgood : (Seed.flow k 0 0).good) {z : ℝ} {n : ℕ} (hz : z ≤ Ray.endTime WallU γ n) :
    Ray.atClock WallU γ z = (γ n).absolute z := by
  have hex : ∃ j, z ≤ Ray.endTime WallU γ j := ⟨n, hz⟩
  set j := sInf {j | z ≤ Ray.endTime WallU γ j} with hj
  have hjm : z ≤ Ray.endTime WallU γ j :=
    Nat.sInf_mem (s := {j | z ≤ Ray.endTime WallU γ j}) hex
  have hjn : j ≤ n := Nat.sInf_le (show n ∈ {j | z ≤ Ray.endTime WallU γ j} from hz)
  exact (absolute_of_consistent hc (exhauster_mono hgood) hjn hjm).symm

theorem atPoint_eq {γ : Ray} (hc : Ray.consistent (exhauster WallU) γ)
    (hgood : (Seed.flow k 0 0).good) {z : ℝ} {n : ℕ} (hz : z ≤ Ray.endTime WallU γ n) :
    Ray.atPoint hWin Complex.I γ z = (γ n).η z + Complex.I := by
  show (Ray.atClock WallU γ z).η z + Complex.I = _
  rw [atClock_eq hc hgood hz]
  simp [PlaneRay.absolute]

/-- Before its exit a stopped coordinate stays strictly above the wall. -/
theorem im_eta {γ : Ray} (hc : Ray.consistent (exhauster WallU) γ)
    (hgood : (Seed.flow k 0 0).good)
    (hadm : ∀ j, (γ j).admissibleTo (Ray.endTime WallU γ j)) {z : ℝ} {n : ℕ}
    (hz : z ≤ Ray.endTime WallU γ n) : -1 < ((γ n).η z).im := by
  have hEx : Exhausts WallU (exhauster WallU) :=
    exhausts_exhauster n22_1 hgood (properData_aroundI 0)
  have hcl : (γ n).η z ∈ closure (points (exhauster WallU n)) := by
    have hcont : ContinuousOn (γ n).η (Iic (Ray.endTime WallU γ n)) := (hadm n).1.2.2.1
    have htd : Tendsto (γ n).η (𝓝[<] z) (𝓝 ((γ n).η z)) :=
      (hcont z hz).mono fun w (hw : w < z) => hw.le.trans hz
    refine mem_closure_of_tendsto htd ?_
    filter_upwards [self_mem_nhdsWithin] with w (hw : w < z)
    exact (hc n).1.2.1 w (hw.trans_le hz)
  have h1 : (γ n).η z ∈ points (exhauster WallU (n+1)) := (hEx.1 n).2.2 hcl
  have h2 : (γ n).η z ∈ points WallU :=
    (hEx.1 (n+1)).1.2.2.2 (subset_closure h1)
  exact mem_aroundI.1 h2

/-- The landing values: along the path before the landing time the image tends to the real
point received at the landing point. -/
theorem landing_tendsto {c : Curve} {t x' z : ℝ} (hl : Landing obs J c t x')
    (hobs : points obs ⊆ IGBlueprint.H) (hrec : receives e f a x' z) :
    Tendsto (fun u => f (value (c.run u)) + Complex.I) (𝓝[<] t) (𝓝 (z:ℂ)) := by
  obtain ⟨ht, -, hrun, himg⟩ := hl
  obtain ⟨-, hfx, ⟨ρ, F, hρ, hFd, hFe, -⟩, -⟩ := hrec
  have hev : ∀ᶠ u in 𝓝[<] t, u ∈ Ioo 0 t := Ioo_mem_nhdsLT ht.1
  have hpt : ∀ᶠ u in 𝓝[<] t, pt (value (c.run u)) = c.run u ∧ value (c.run u) ∈ points obs := by
    filter_upwards [hev] with u hu
    obtain ⟨w, hw, hwe⟩ := himg (mem_image_of_mem _ hu)
    rw [← hwe]
    exact ⟨rfl, hw⟩
  have hw : Tendsto (fun u => value (c.run u)) (𝓝[<] t) (𝓝 (x':ℂ)) := by
    refine OnePoint.isOpenEmbedding_coe.isEmbedding.tendsto_nhds_iff.2 ?_
    have h1 : Tendsto c.run (𝓝[<] t) (𝓝 (pt (x':ℂ))) := by
      have h := (N17_2Window.continuous_run c).tendsto t
      rw [hrun] at h
      exact h.mono_left nhdsWithin_le_nhds
    refine h1.congr' ?_
    exact hpt.mono fun u hu => hu.1.symm
  have hxcl : (x':ℂ) ∈ closure IGBlueprint.H :=
    mem_closure_of_tendsto hw (hpt.mono fun u hu => hobs hu.2)
  have hxb : (x':ℂ) ∈ ball (x':ℂ) ρ := mem_ball_self hρ
  have hF : Tendsto (fun u => F (value (c.run u))) (𝓝[<] t) (𝓝 (F x')) :=
    (hFd.continuousOn.continuousAt (isOpen_ball.mem_nhds hxb)).tendsto.comp hw
  have hf : Tendsto (fun u => f (value (c.run u))) (𝓝[<] t) (𝓝 (f x')) := by
    rw [← hFe ⟨hxb, hxcl⟩]
    refine hF.congr' ?_
    filter_upwards [hpt, hw.eventually (isOpen_ball.mem_nhds hxb)] with u hu hub
    exact hFe ⟨hub, subset_closure (hobs hu.2)⟩
  rw [← hfx]
  exact hf.add_const _

theorem joinPrefixes (hr : ReadyAt i s k e r y f a) (hw : Choice k d e r y f a m obs I J)
    (h : Starts k i s r x.1 c t) (hl : Landing obs J c t x')
    (hp : ∀ u ∈ Ico 0 t, ∃ v w, w ∈ Ioo u t ∧ PartialMatch s f x.1 c v w) :
    orderedPrefixes s r.2 f x.1 c t x' := by
  obtain ⟨hadm, hcon, hreg, hsup, hc0, -, hinj, hmaps, hgood⟩ := h
  have hl' := hl
  obtain ⟨ht, hx', hrun, himg⟩ := hl'
  set γ := x.1 with hγ
  have hsI : Ray.live WallU γ s := ⟨i, (hsup 0).2.1.le⟩
  have hclock : Ray.atClock WallU γ s = r.2 := by
    rw [atClock_eq hcon hgood (n := i) (hsup 0).2.1.le]
    exact (hsup 0).2.2
  have hobs : points obs ⊆ IGBlueprint.H := hw.window.2.2.1
  obtain ⟨_,_,_,_,_,_,hsub,_,_,_,_,hfi,_⟩ := hw.fit
  dsimp only at hsub hfi
  have hfinj : InjOn f (points obs) := hfi.mono hsub
  have huniq (u1 : ℝ) (h1 : u1 ∈ Ioo 0 t) (u2 : ℝ) (h2 : u2 ∈ Ioo 0 t)
      (he : f (value (c.run u1)) = f (value (c.run u2))) : u1 = u2 := by
    obtain ⟨w1, hw1, hw1e⟩ := himg (mem_image_of_mem _ h1)
    obtain ⟨w2, hw2, hw2e⟩ := himg (mem_image_of_mem _ h2)
    rw [← hw1e, ← hw2e] at he
    have h3 : w1 = w2 := hfinj hw1 hw2 he
    refine hinj ⟨h1.1.le, h1.2.le⟩ ⟨h2.1.le, h2.2.le⟩ ?_
    rw [← hw1e, ← hw2e, h3]
  -- partial matches ending before the landing time
  set M : ℝ → ℝ → (ℝ → ℝ) → Prop := fun v w τ => (s:ℝ) < v ∧ Ray.live WallU γ v ∧ w < t ∧
    StrictMonoOn τ (Ioc (s:ℝ) v) ∧ BijOn τ (Ioc (s:ℝ) v) (Ioc 0 w) ∧
    ∀ z ∈ Ioc (s:ℝ) v, Ray.atPoint hWin Complex.I γ z = f (value (c.run (τ z))) + Complex.I
    with hM
  have hget (u : ℝ) (hu : u ∈ Ico 0 t) : ∃ v w τ, u < w ∧ M v w τ := by
    obtain ⟨v, w, hwm, hv, hlive, τ, h1, h2, h3⟩ := hp u hu
    exact ⟨v, w, τ, hwm.1, hv, hlive, hwm.2, h1, h2, h3⟩
  have hIoo {v w : ℝ} {τ : ℝ → ℝ} (h : M v w τ) {z : ℝ} (hz : z ∈ Ioc (s:ℝ) v) :
      τ z ∈ Ioo 0 t :=
    ⟨(h.2.2.2.2.1.mapsTo hz).1, (h.2.2.2.2.1.mapsTo hz).2.trans_lt h.2.2.1⟩
  have hagree {v1 w1 v2 w2 : ℝ} {τ1 τ2 : ℝ → ℝ} (h1 : M v1 w1 τ1) (h2 : M v2 w2 τ2) {z : ℝ}
      (hz1 : z ∈ Ioc (s:ℝ) v1) (hz2 : z ∈ Ioc (s:ℝ) v2) : τ1 z = τ2 z := by
    refine huniq _ (hIoo h1 hz1) _ (hIoo h2 hz2) ?_
    have h := (h1.2.2.2.2.2 z hz1).symm.trans (h2.2.2.2.2.2 z hz2)
    exact add_right_cancel h
  -- the landing values
  obtain ⟨z0, -, hrec⟩ := hw.read x' hx'
  have hgl := landing_tendsto (c := c) (t := t) hl hobs hrec
  have hcover (v : ℝ) (hv : Ray.live WallU γ v) (hsv : (s:ℝ) < v) :
      ∃ v1 w τ, v ≤ v1 ∧ M v1 w τ := by
    by_contra hno
    set S : Set ℝ := {v1 | ∃ w τ, M v1 w τ} with hS
    have hlt : ∀ v1 ∈ S, v1 < v := fun v1 ⟨w, τ, h⟩ =>
      not_le.1 fun hle => hno ⟨v1, w, τ, hle, h⟩
    have hbdd : BddAbove S := ⟨v, fun v1 h => (hlt v1 h).le⟩
    obtain ⟨v1, w1, τ1, -, h1⟩ := hget 0 ⟨le_rfl, ht.1⟩
    have hne : S.Nonempty := ⟨v1, w1, τ1, h1⟩
    set mm := sSup S with hmm
    have hsm : (s:ℝ) < mm := h1.1.trans_le (le_csSup hbdd ⟨w1, τ1, h1⟩)
    have hmv : mm ≤ v := csSup_le hne fun v1 h => (hlt v1 h).le
    obtain ⟨n, hn⟩ := hv
    have hmn : mm ≤ Ray.endTime WallU γ n := hmv.trans hn
    have hlim : Tendsto (fun z => Ray.atPoint hWin Complex.I γ z) (𝓝[<] mm) (𝓝 (z0:ℂ)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨l, hlt', hlsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).1
        (Metric.tendsto_nhds.1 hgl ε hε)
      set u0 := max ((l + t)/2) 0 with hu0
      have hu0m : u0 ∈ Ico 0 t :=
        ⟨le_max_right _ _, max_lt (by linarith [show l < t from hlt']) ht.1⟩
      obtain ⟨v2, w2, τ2, hw2, h2⟩ := hget u0 hu0m
      have hw2pos : 0 < w2 := hu0m.1.trans_lt hw2
      obtain ⟨v0, hv0, hv0e⟩ := h2.2.2.2.2.1.surjOn ⟨hw2pos, le_rfl⟩
      have hv0m : v0 < mm := by
        obtain ⟨v3, w3, τ3, hw3, h3⟩ := hget w2 ⟨hw2pos.le, h2.2.2.1⟩
        have hv03 : v0 < v3 := by
          by_contra hcon'
          have h3v : v3 ∈ Ioc (s:ℝ) v2 := ⟨h3.1, (not_lt.1 hcon').trans hv0.2⟩
          have h33 : v3 ∈ Ioc (s:ℝ) v3 := ⟨h3.1, le_rfl⟩
          have e1 := hagree h2 h3 h3v h33
          have e2 : τ3 v3 = w3 := by
            obtain ⟨p, hp1, hp2⟩ := h3.2.2.2.2.1.surjOn ⟨(hw2pos.trans hw3), le_rfl⟩
            refine le_antisymm (h3.2.2.2.2.1.mapsTo h33).2 ?_
            rw [← hp2]
            exact h3.2.2.2.1.monotoneOn hp1 h33 hp1.2
          have e3 : τ2 v3 ≤ w2 := (h2.2.2.2.2.1.mapsTo h3v).2
          linarith
        exact hv03.trans_le (le_csSup hbdd ⟨w3, τ3, h3⟩)
      filter_upwards [Ioo_mem_nhdsLT hv0m] with z hz
      obtain ⟨v4, ⟨w4, τ4, h4⟩, hzv4⟩ := exists_lt_of_lt_csSup hne hz.2
      have hz4 : z ∈ Ioc (s:ℝ) v4 := ⟨hv0.1.trans hz.1, hzv4.le⟩
      have h04 : v0 ∈ Ioc (s:ℝ) v4 := ⟨hv0.1, (hz.1.trans hzv4).le⟩
      have e1 : τ4 v0 = w2 := (hagree h4 h2 h04 hv0).trans hv0e
      have e2 : w2 < τ4 z := e1 ▸ h4.2.2.2.1 h04 hz4 hz.1
      have hmem : τ4 z ∈ Ioo l t := by
        refine ⟨?_, (hIoo h4 hz4).2⟩
        have h5 : (l+t)/2 ≤ u0 := le_max_left _ _
        linarith [show l < t from hlt']
      rw [h4.2.2.2.2.2 z hz4]
      exact hlsub hmem
    have hlim2 : Tendsto (fun z => Ray.atPoint hWin Complex.I γ z) (𝓝[<] mm)
        (𝓝 ((γ n).η mm + Complex.I)) := by
      have hcont : ContinuousOn (γ n).η (Iic (Ray.endTime WallU γ n)) := (hadm n).1.2.2.1
      have htd : Tendsto (γ n).η (𝓝[<] mm) (𝓝 ((γ n).η mm)) :=
        (hcont mm hmn).mono fun w (hw' : w < mm) => hw'.le.trans hmn
      refine (htd.add_const Complex.I).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z (hz : z < mm)
      exact (atPoint_eq hcon hgood (hz.le.trans hmn)).symm
    have he := tendsto_nhds_unique hlim hlim2
    have him := congrArg Complex.im he
    simp at him
    have h5 := im_eta hcon hgood hadm hmn
    linarith
  -- glue
  set D := {v | Ray.live WallU γ v} ∩ Ioi (s:ℝ) with hD
  have hex : ∀ v, ∃ u : ℝ, v ∈ D → ∃ v1 w τ, v ≤ v1 ∧ M v1 w τ ∧ u = τ v := by
    intro v
    by_cases hv : v ∈ D
    · obtain ⟨v1, w, τ, hle, h⟩ := hcover v hv.1 hv.2
      exact ⟨τ v, fun _ => ⟨v1, w, τ, hle, h, rfl⟩⟩
    · exact ⟨0, fun h => absurd h hv⟩
  choose T hT using hex
  have hTeq {v1 w : ℝ} {τ : ℝ → ℝ} (h : M v1 w τ) {v : ℝ} (hv : v ∈ Ioc (s:ℝ) v1) :
      v ∈ D ∧ T v = τ v := by
    have hvD : v ∈ D := by
      obtain ⟨n, hn⟩ := h.2.1
      exact ⟨⟨n, hv.2.trans hn⟩, hv.1⟩
    obtain ⟨v2, w2, τ2, hle, h2, he⟩ := hT v hvD
    exact ⟨hvD, he.trans (hagree h2 h ⟨hv.1, hle⟩ hv)⟩
  have hmatch (v : ℝ) (hv : v ∈ D) : ∃ v1 w τ, M v1 w τ ∧ v ∈ Ioc (s:ℝ) v1 := by
    obtain ⟨v1, w, τ, hle, h⟩ := hcover v hv.1 hv.2
    exact ⟨v1, w, τ, h, hv.2, hle⟩
  refine ⟨hcon, hadm, hreg, hsI, hclock, ht, hc0, hrun, hinj, hmaps, T, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro v1 hv1 v2 hv2 h12
    obtain ⟨v3, w, τ, h, h2⟩ := hmatch v2 hv2
    have h1 : v1 ∈ Ioc (s:ℝ) v3 := ⟨hv1.2, h12.le.trans h2.2⟩
    rw [(hTeq h h1).2, (hTeq h h2).2]
    exact h.2.2.2.1 h1 h2 h12
  · intro v hv
    obtain ⟨v1, w, τ, h, h1⟩ := hmatch v hv
    rw [(hTeq h h1).2]
    exact hIoo h h1
  · intro v1 hv1 v2 hv2 h12
    have hmono : ∀ p ∈ D, ∀ q ∈ D, p < q → T p < T q := by
      intro p hp' q hq hpq
      obtain ⟨v3, w, τ, h, h2⟩ := hmatch q hq
      have h1 : p ∈ Ioc (s:ℝ) v3 := ⟨hp'.2, hpq.le.trans h2.2⟩
      rw [(hTeq h h1).2, (hTeq h h2).2]
      exact h.2.2.2.1 h1 h2 hpq
    rcases lt_trichotomy v1 v2 with h | h | h
    · exact absurd h12 (hmono v1 hv1 v2 hv2 h).ne
    · exact h
    · exact absurd h12 (hmono v2 hv2 v1 hv1 h).ne'
  · intro u hu
    obtain ⟨v1, w, τ, huw, h⟩ := hget u ⟨hu.1.le, hu.2⟩
    obtain ⟨v0, hv0, hv0e⟩ := h.2.2.2.2.1.surjOn ⟨hu.1, huw.le⟩
    exact ⟨v0, (hTeq h hv0).1, (hTeq h hv0).2.trans hv0e⟩
  · intro v hv
    obtain ⟨v1, w, τ, h, h1⟩ := hmatch v hv
    rw [(hTeq h h1).2]
    exact h.2.2.2.2.2 v h1

theorem wallOfPrefixes (two : I2 k) (hr : ReadyAt i s k e r y f a)
    (hw : Choice k d e r y f a m obs I J) (ht : typical k e d x)
    (hl : Landing obs J c t x') (ho : orderedPrefixes s r.2 f x.1 c t x') :
    x ∈ wallSet k e (Ioo (-d) d) := by
  have hl' := hl
  obtain ⟨ht1, hx', -, himg⟩ := hl'
  have ho' := ho
  obtain ⟨hcon, hadm, -, ⟨j0, hj0⟩, hclock, -, -, -, -, -, τ, hτm, hτb, hτe⟩ := ho'
  obtain ⟨z0, hz0, hrec⟩ := hw.read x' hx'
  have hterm := two i s e r y f a hr x.1 c t x' z0 ho hrec
  have hflow : flowing k := by
    obtain ⟨-, -, -, -, b, j, q, d', U, F, S, -, h253, -⟩ := hr
    exact h253.2.2.2.2.1
  have hgood : (Seed.flow k 0 0).good := Lib.PlaneTurn.flow_good hflow
  have hr1 : r.1 = s := hr.1
  have hball : r.2.trace s ⊆ closedBall 0 (1/2) := hr.2.2.2.1
  have hz2 : |z0| < 2 := abs_lt.2 ⟨by linarith [hz0.1, min_le_right d 2],
    hz0.2.trans_le (min_le_right d 2)⟩
  have hzd : z0 ∈ Ioo (-d) d :=
    ⟨by linarith [hz0.1, min_le_left d 2], hz0.2.trans_le (min_le_left d 2)⟩
  have hrange : Ray.rangeAt hWin Complex.I x.1 ⊆ ball 0 2 := by
    unfold Ray.rangeAt
    refine iUnion_subset fun n => ?_
    have he : (Ray.geometry hWin Complex.I x.1 n).finiteTrace =
        insert Complex.I ((fun u => (x.1 n).η u + Complex.I) '' Iic (Ray.endTime WallU x.1 n)) :=
      PrefixMap.finiteTrace_prefixTo_map (hadm n).1 Complex.I
    rw [he]
    refine insert_subset (by simp) ?_
    rintro _ ⟨u, hu, rfl⟩
    rw [mem_ball_zero_iff]
    show ‖(x.1 n).η u + Complex.I‖ < 2
    rcases le_or_gt u s with hus | hus
    · have h1 : (x.1 n).η u = r.2.η u := by
        have h2 : u ≤ Ray.endTime WallU x.1 j0 := hus.trans hj0
        have h3 : (x.1 n).η u = (x.1 j0).η u := by
          have h4 := (atPoint_eq hcon hgood hu).symm.trans (atPoint_eq hcon hgood h2)
          exact add_right_cancel h4
        rw [h3, ← hclock, atClock_eq hcon hgood hj0]
        simp [PlaneRay.absolute, min_eq_right hus]
      have h5 : r.2.η u ∈ r.2.trace s :=
        mem_insert_of_mem _ (mem_image_of_mem _ (mem_Iic.2 hus))
      have h6 := mem_closedBall_zero_iff.1 (hball h5)
      have h7 := norm_add_le (r.2.η u) Complex.I
      rw [Complex.norm_I] at h7
      rw [h1]
      linarith
    · have huD : u ∈ {v | Ray.live WallU x.1 v} ∩ Ioi (s:ℝ) := ⟨⟨n, hu⟩, hus⟩
      have h1 := hτe u huD
      rw [atPoint_eq hcon hgood hu] at h1
      obtain ⟨w, hwm, hwe⟩ := himg (mem_image_of_mem _ (hτb.mapsTo huD))
      rw [h1, ← hwe]
      exact hw.window.2.2.2.2.2.2 w hwm
  have hlands : Ray.lands hWin Complex.I x.1 (realPt z0) := by
    intro ε hε
    have hgl := landing_tendsto (c := c) (t := t) hl hw.window.2.2.1 hrec
    have h1 : Tendsto (fun u => sdist (pt (f (value (c.run u)) + Complex.I)) (realPt z0))
        (𝓝[<] t) (𝓝 (sdist (realPt z0) (realPt z0))) :=
      Filter.Tendsto.comp (g := fun p : Sph × Sph => sdist p.1 p.2)
        (f := fun u => (pt (f (value (c.run u)) + Complex.I), realPt z0))
        (CurveRepMeasurable.continuous_sdist.tendsto (realPt z0, realPt z0))
        ((OnePoint.continuous_coe.tendsto _ |>.comp hgl).prodMk_nhds tendsto_const_nhds)
    have h2 : sdist (realPt z0) (realPt z0) = 0 := by
      exact IGBlueprint.Lib.sdist_self _
    rw [h2] at h1
    obtain ⟨l, hl1, hl2⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).1
      (h1.eventually (gt_mem_nhds hε))
    set u0 := max ((l+t)/2) (t/2) with hu0
    have hu0m : u0 ∈ Ioo 0 t :=
      ⟨lt_of_lt_of_le (by linarith [ht1.1]) (le_max_right _ _),
        max_lt (by linarith [show l < t from hl1]) (by linarith [ht1.1])⟩
    obtain ⟨v0, hv0, hv0e⟩ := hτb.surjOn hu0m
    obtain ⟨n, hn⟩ := hv0.1
    refine ⟨n, fun u hu hlt => ?_⟩
    have hv0u : v0 < u := hn.trans_lt hlt
    have huD : u ∈ {v | Ray.live WallU x.1 v} ∩ Ioi (s:ℝ) :=
      ⟨hu, lt_trans hv0.2 hv0u⟩
    have h3 : u0 < τ u := hv0e ▸ hτm hv0 huD hv0u
    have h4 : τ u ∈ Ioo l t := by
      refine ⟨?_, (hτb.mapsTo huD).2⟩
      have h5 : (l+t)/2 ≤ u0 := le_max_left _ _
      linarith [show l < t from hl1]
    rw [hτe u huD]
    exact hl2 h4
  exact ht.2.2.2 z0 hzd hz2 hrange hlands hterm

end IGBlueprint.Lib.N27_1.Q025.Half
