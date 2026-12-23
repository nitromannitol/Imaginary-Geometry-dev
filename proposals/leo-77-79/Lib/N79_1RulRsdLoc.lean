import IGBlueprint.Lib.N79_1RulRsdHgt
import IGBlueprint.Lib.N79_1RulRayDet
import IGBlueprint.Lib.N79_1RulMetRay
import IGBlueprint.Lib.N27_3_FlatDiff
import IGBlueprint.Lib.N29_12FinTest
import IGBlueprint.Lib.N27_1PrefixState

/-!
# Node 79.1, `SidesStep`: the local ray is read near itself

`Rays`: one ray gives the local ray, and its stops at the exits from the windows `cw a` are read from the field on `cw b`.
`same_ray`: two such fields which agree on a neighborhood of the ray of the first have the same local ray.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1Rul.Rsd

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Rul IGBlueprint.Lib.N79_1Rul.Law IGBlueprint.Lib.N79_1Rul.Ray
open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N79_1RulOrd IGBlueprint.Lib.N79_1RulMet IGBlueprint.Lib.N79_1Plane
open IGBlueprint.Lib.N79_1PosSta (E map_facts maps_window)
open IGBlueprint.Lib.N79_1Pos (corr)

variable {p : PairParameters} {I : AnnularCut} {c z : ℂ} {δ η : ℝ}

/-- The local ray, as a ray read in small windows. -/
def Rays (p : PairParameters) (I : AnnularCut) (hq : flowing p.q) (hG : PlaneGraph (sd p.q)) (s : Bool) (c z : ℂ) (δ η : ℝ) (h : Fld I.window)
    (R : Curve) : Prop :=
  ∃ e : PlaneRay, Nice e ∧ R = seen e z (e.exitTime (win (ball (c - z) δ))) ∧ ∀ a b, Pr (N28_4Fin.cw a) (N28_4Fin.cw b) →
    points (N28_4Fin.cw b) ⊆ ball (c - z) η →
      lg hq hG (N28_4Fin.cw a) (N28_4Fin.cw b) (reduceField (sd p.q).r (moveField (N28_4Fin.cw b) z (AnnularCut.pathAngle p s * (sd p.q).σ)
        (I.angularField p h (win (ball c η))))) = e.exitPath (N28_4Fin.cw a)

/-- The reading in a small window uses the field only over that window. -/
theorem move_congr (hI : I.marked) (hU : ball c η ⊆ I.openStrip) (hi : InjOn (E I) (ball c η)) {O W : Window} (hO : O ≤ I.window) {k : ℝ}
    (hW : ∀ w ∈ points W, w + z ∈ ball c η ∧ E I (w + z) ∈ points O) {x y : Fld I.window} (e : restrictField O x = restrictField O y) :
    moveField W z k (I.angularField p x (win (ball c η))) = moveField W z k (I.angularField p y (win (ball c η))) := by
  have hB : points (win (ball c η)) = ball c η := N79_1.points_disc _ _
  have hc : ContinuousOn (E I) (ball c η) := (map_facts hI).1.continuousOn.mono hU
  let V : Window := ⟨ball c η ∩ E I ⁻¹' points O, hc.isOpen_inter_preimage isOpen_ball O.isOpen⟩
  have hVB : V ≤ win (ball c η) := fun v hv => (hB.symm ▸ hv.1 : v ∈ points (win (ball c η)))
  have hVs : points V ⊆ I.openStrip := fun v hv => hU hv.1
  have h1 : ∀ x : Fld I.window, moveField W z k (I.angularField p x (win (ball c η))) = moveField W z k (I.angularField p x V) := fun x => by
    rw [← angular_restrict hI hVB (by rw [hB]; exact hU) (by rw [hB]; exact hi) x]
    exact (N27_3.pullAdd_restrict_any (fun w hw => hW w hw) hVB (differentiableOn_id.add_const z)
      (add_left_injective z).injOn continuousOn_const _).symm
  have h2 : ∀ x : Fld I.window, I.angularField p x V = pullAdd V (E I) (corr p I) (restrictField O x) := fun x =>
    (N27_3.pullAdd_restrict_any (show MapsTo (E I) (points V) (points O) from fun v hv => hv.2) hO ((map_facts hI).1.mono hVs) (hi.mono fun v hv => hv.1)
      ((corr_cont p hI).mono hVs) x).symm
  rw [h1, h1, h2, h2, e]

/-- **Two fields which agree near the ray of the first have the same ray.** -/
theorem same_ray (hI : I.marked) (hq : flowing p.q) (hG : PlaneGraph (sd p.q)) {s : Bool} (hz : z ∈ ball c δ) (h1 : δ < η)
    (hU : ball c η ⊆ I.openStrip) (hi : InjOn (E I) (ball c η)) {O : Window} (hO : O ≤ I.window) {x y : Fld I.window} {R R' : Curve}
    (hx : Rays p I hq hG s c z δ η x R) (hy : Rays p I hq hG s c z δ η y R') (e : restrictField O x = restrictField O y)
    (hw : points I.window \ points (off I R) ⊆ points O) : R = R' := by
  obtain ⟨a, na, ra, la⟩ := hx
  obtain ⟨b, nb, rb, lb⟩ := hy
  set V : Window := win (ball (c - z) δ) with hV
  set T := a.exitTime V with hT
  have hz0 : (0 : ℂ) ∈ ball (c - z) δ := by
    rw [mem_ball_iff_norm] at hz ⊢
    simpa [norm_sub_rev] using hz
  have hin : ∀ t ∈ Icc (0 : ℝ) 1, R.run t ∈ pt '' closedBall c δ := fun t ht => by
    have h4 := N79_1Angle.seen_mem (na.ridge z) hz0 le_rfl zero_lt_one le_rfl t ht
    rw [ra, ← N1_1.part_zero_one (N79_1Plane.seen _ _ _)]
    exact h4
  have hRs : R.trace ⊆ I.strip := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨w, hw, hw'⟩ := hin t ht
    exact ⟨w, hU (closedBall_subset_ball h1 hw), hw'⟩
  -- the ray, seen from its seed
  set K : Set ℂ := (fun t => value (R.run t) - z) '' Icc (0 : ℝ) 1 with hK
  have hcont : ContinuousOn (fun t => value (R.run t) - z) (Icc (0 : ℝ) 1) := (val_cont hRs).sub continuousOn_const
  have hKc : IsCompact K := isCompact_Icc.image_of_continuousOn hcont
  have hKi : IsConnected K := (isConnected_Icc zero_le_one).image _ hcont
  have hKt : a.trace T ⊆ K := fun w hw => by
    have h3 : pt (w + z) ∈ R.trace := by
      rw [ra]
      unfold seen
      rw [N7_1C.trace_map _ (N5_2.continuous_translate _), N27_1.PrefixState.trace_prefixTo (fun t => (na.full.can.2 t).1)]
      exact ⟨pt w, ⟨w, hw, rfl⟩, rfl⟩
    obtain ⟨t, ht, h4⟩ := h3
    refine ⟨t, ht, ?_⟩
    show value (R.run t) - z = w
    rw [h4]; exact add_sub_cancel_right w z
  let W : Set ℂ := (fun w => w + z) ⁻¹' (ball c η ∩ E I ⁻¹' points O)
  have hWo : IsOpen W := (((map_facts hI).1.continuousOn.mono hU).isOpen_inter_preimage isOpen_ball O.isOpen).preimage (continuous_add_const z)
  have hKW : K ⊆ W := by
    rintro _ ⟨t, ht, rfl⟩
    have h3 : value (R.run t) ∈ closedBall c δ := by
      obtain ⟨w, hw, hw'⟩ := hin t ht
      rw [← hw']; exact hw
    have h4 : value (R.run t) ∈ ball c η := closedBall_subset_ball h1 h3
    have h6 : value (R.run t) ∈ ball c η ∩ E I ⁻¹' points O := ⟨h4, hw ⟨maps_window hI (hU h4), notMem_off hI ht (hU h4)⟩⟩
    show value (R.run t) - z + z ∈ ball c η ∩ E I ⁻¹' points O
    rwa [sub_add_cancel]
  obtain ⟨i, i1, i2, i3⟩ := N28_4Fin.exists_cw hKc hKi hWo hKW
  obtain ⟨j, j1, j2, j3⟩ := N28_4Fin.exists_cw hKc hKi (N28_4Fin.cw i).isOpen i1
  have h0 : (0 : ℂ) ∈ points (N28_4Fin.cw j) := j1 (hKt (mem_insert _ _))
  have hP : Pr (N28_4Fin.cw j) (N28_4Fin.cw i) := ⟨h0, j2, i2, ⟨N28_4Fin.compact_cw j, j3⟩, N28_4Fin.compact_cw i⟩
  have hWi : ∀ w ∈ points (N28_4Fin.cw i), w + z ∈ ball c η ∧ E I (w + z) ∈ points O := fun w hw => i3 (subset_closure hw)
  have hWb : points (N28_4Fin.cw i) ⊆ ball (c - z) η := fun w hw => by
    have := (hWi w hw).1
    rw [mem_ball_iff_norm] at this ⊢
    rwa [show w - (c - z) = w + z - c by ring]
  have key : a.exitPath (N28_4Fin.cw j) = b.exitPath (N28_4Fin.cw j) := by
    rw [← la j i hP hWb, ← lb j i hP hWb, move_congr hI hU hi hO hWi e]
  obtain ⟨-, m, hm⟩ := N26_1Fin.past_unique na.full.st.1 nb.full.st.1 (na.full.can.2 _).1 (nb.full.can.2 _).1
    (na.full.can.2 (a.exitTime (N28_4Fin.cw j))).2 (nb.full.can.2 (b.exitTime (N28_4Fin.cw j))).2 key
  have hlt : T < a.exitTime (N28_4Fin.cw j) := by
    by_contra hn
    exact (na.full.lv _ h0 (N28_4Fin.compact_cw j)).1 (j1 (hKt (mem_insert_of_mem _ ⟨_, mem_Iic.2 (not_lt.1 hn), rfl⟩)))
  have hVl : N22_1Fin.Leaves V a := by
    refine na.full.lv V (by rw [hV, N79_1.points_disc]; exact hz0) ?_
    rw [hV, N79_1.points_disc]
    exact (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
  have h5 : b.exitTime V = T := N22_1Fin.exitTime_congr (a := a.addIndex m) (T := a.exitTime (N28_4Fin.cw j)) hm hVl hlt.le
  have h6 : a.exitPath V = b.exitPath V := N22_1Fin.exitPath_congr h5.symm fun u hu => hm.η (mem_Iic.2 ((mem_Iic.1 hu).trans hlt.le))
  rw [ra, rb]
  exact congrArg (fun C : Curve => C.map (translate z)) h6

end IGBlueprint.Lib.N79_1Rul.Rsd
