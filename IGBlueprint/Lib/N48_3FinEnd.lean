import IGBlueprint.Lib.N48_3FinDefs
import IGBlueprint.Lib.N48_1FinLens
import IGBlueprint.Lib.N36_2FinTarAbs
import IGBlueprint.Lib.N57_1FinSpl
import IGBlueprint.Lib.N15_6

/-!
# Node 48.3, step `EndStep`: the reversed graph is at the pole at its end only

`zero_once`: let `A` fill the half-plane and let its projection `b` to the pole be a chord whose survivors stay away from the start. If `A`
is at the start `0` again at the time `r`, take a mark visited before `r`. It is in the survivor of a small positive time of `b`. The curve
has then left all other components for ever, so it is not near `0` afterwards. `bare_zero`: this holds for the filling of the bare field.
`pair_run`: the reversed graph in the clock of the filling.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N48_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N36_2Fin
open IGBlueprint.Lib.N48_1Fin (pairG)

local notation "I" => unitInterval

variable {A b : Curve} {K : ℝ} {G : HGraph}

/-- A point of the half-plane is in the survivor of each small time of a curve from `0`. -/
theorem early (h0 : b.run 0 = pt 0) {v : ℂ} (hv : v ∈ H) : ∃ t ∈ Ioo (0:ℝ) 1, pt v ∈ Sv (Past b t) pole := by
  have hv' : 0 < v.im := hv
  have h1 : {x : Sph | ∃ w : ℂ, ‖w‖ < v.im ∧ x = pt w} ∈ 𝓝 (b.run 0) := by
    rw [h0]
    have h2 : IsOpen (pt '' Metric.ball (0:ℂ) v.im) := OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
    refine mem_of_superset (h2.mem_nhds ⟨0, Metric.mem_ball_self hv', rfl⟩) ?_
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨w, by simpa using hw, rfl⟩
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 ((N36_2Fin.cont b).continuousAt.eventually h1)
  obtain ⟨t, t1, t2⟩ := exists_between (show 0 < min ε 1 from lt_min hε one_pos)
  have t3 : t < 1 := t2.trans_le (min_le_right _ _)
  have h3 : ∀ x ∈ Past b t, ∃ w : ℂ, ‖w‖ < v.im ∧ x = pt w := by
    rintro _ ⟨s, hs, rfl⟩
    refine h2 ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    exact hs.2.trans_lt (t2.trans_le (min_le_left _ _))
  have hpole : pole ∉ Past b t := fun h => by
    obtain ⟨w, -, e⟩ := h3 _ h
    exact OnePoint.coe_ne_infty _ e.symm
  set γ : ℝ → ℂ := fun y => v + y * Complex.I with hγ
  have cγ : Continuous γ := by fun_prop
  have him : ∀ y, (γ y).im = v.im + y := fun y => by simp [hγ]
  set Q : Set Sph := pt '' (γ '' Ici 0) with hQ
  have pQ : IsPreconnected Q := (isPreconnected_Ici.image _ cγ.continuousOn).image _ OnePoint.continuous_coe.continuousOn
  have hvQ : pt v ∈ Q := ⟨v, ⟨0, self_mem_Ici, by simp [hγ]⟩, rfl⟩
  have sQ : Q ⊆ half \ Past b t := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    have hy' : 0 ≤ y := hy
    have h4 : 0 < (γ y).im := by rw [him]; linarith
    refine ⟨⟨_, h4, rfl⟩, fun h => ?_⟩
    obtain ⟨w, h5, e⟩ := h3 _ h
    rw [← OnePoint.coe_injective e] at h5
    have := Complex.abs_im_le_norm (γ y)
    rw [him, abs_of_pos (by linarith)] at this
    linarith
  have hcl : pole ∈ closure Q := by
    refine mem_closure_iff_nhds.2 fun O hO => ?_
    obtain ⟨r, r0, hr⟩ := far_nhds hO
    refine ⟨pt (γ (r+1)), hr _ ?_, ⟨_, ⟨r+1, by simp; linarith, rfl⟩, rfl⟩⟩
    have := Complex.abs_im_le_norm (γ (r+1))
    rw [him, abs_of_pos (by linarith)] at this
    linarith
  refine ⟨t, ⟨t1, t3⟩, ?_⟩
  unfold Sv activeRegion
  rw [ite_eq_right hpole]
  exact ⟨sQ hvQ, closure_mono (pQ.subset_connectedComponentIn hvQ sQ) hcl⟩

/-- **The filling is at its start once.** -/
theorem zero_once {z : SeedList} (hz : inHalf z) (hs : Shape A) (hd : A.denseVisits z) {Q : ℝ → ℝ} (P : Prj A b pole 1 Q)
    (h0 : b.run 0 = pt 0) (he : EndScreen b) : A.times (pt 0) = {0} := by
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hs
  have hzH : ∀ i, z i ∈ H := fun i => hz.1.1 (mem_range_self i)
  have hone : ∀ i, A.times (pt (z i)) = {A.firstTime {pt (z i)}} := fun i => times_of_once (hd.1 i)
  -- times of marks are dense
  have hdt : ∀ x y : ℝ, 0 ≤ x → x < y → y ≤ 1 → ∃ i, A.firstTime {pt (z i)} ∈ Ioo x y := fun x y hx hxy hy => by
    obtain ⟨m, h1, h2⟩ := exists_between hxy
    obtain ⟨_, h3, ⟨i, rfl⟩⟩ := mem_closure_iff.1 (hd.2 ⟨hx.trans h1.le, h2.le.trans hy⟩) (Ioo x y) isOpen_Ioo ⟨h1, h2⟩
    exact ⟨i, h3⟩
  refine Subset.antisymm (fun r hr => ?_) (singleton_subset_iff.2 ⟨⟨le_rfl, zero_le_one⟩, s1⟩)
  by_contra hr0
  have r0 : 0 < r := lt_of_le_of_ne hr.1.1 fun e => hr0 e.symm
  -- a mark before `r` and a small time of the chord
  obtain ⟨i, i1, i2⟩ := hdt 0 r le_rfl r0 hr.1.2
  obtain ⟨t, ht, hsv⟩ := early h0 (hzH i)
  obtain ⟨s, hsI, rfl⟩ : t ∈ Q '' Icc 0 1 := P.img.symm ▸ (⟨ht.1.le, ht.2.le⟩ : t ∈ I)
  rw [← P.sv s hsI] at hsv
  have hs1 : s < 1 := lt_of_le_of_ne hsI.2 fun e => by
    subst e
    have : pole ∈ Past A 1 := ⟨1, ⟨zero_le_one, le_rfl⟩, s2⟩
    rw [sv_empty this] at hsv
    exact hsv
  have hpast : (A.part 0 s).trace = Past A s := trace_zero A hsI
  have hti : A.run (A.firstTime {pt (z i)}) = pt (z i) := (first_mem (hd.1 i)).2
  have hpA : pole ∉ Past A s := fun h => by rw [sv_empty h] at hsv; exact hsv
  have hsi : s < A.firstTime {pt (z i)} := by
    by_contra hn
    have h1 : pt (z i) ∈ Past A s := ⟨_, ⟨i1.le, not_lt.1 hn⟩, hti⟩
    unfold Sv activeRegion at hsv
    rw [ite_eq_right hpA] at hsv
    exact hsv.1.2 h1
  -- a mark near `0` just before `r`
  obtain ⟨ε, hε, -, h2⟩ := he (Q s) ⟨ht.1, ht.2.le⟩
  have h3 : ∀ᶠ x in 𝓝 r, A.run x ∈ sBall (pt 0) ε :=
    (N36_2Fin.cont A).continuousAt.eventually_mem (by rw [hr.2]; exact (N57_1Fin.isOpen_sBall ε).mem_nhds (N57_1Fin.zero_sBall hε))
  obtain ⟨δ, hδ, h4⟩ := Metric.eventually_nhds_iff.1 h3
  obtain ⟨j, j1, j2⟩ := hdt (max (A.firstTime {pt (z i)}) (r - δ)) r (i1.le.trans (le_max_left _ _)) (max_lt i2 (by linarith)) hr.1.2
  have j3 := (le_max_left _ _).trans_lt j1
  have j4 := (le_max_right _ _).trans_lt j1
  have htj : A.run (A.firstTime {pt (z j)}) = pt (z j) := (first_mem (hd.1 j)).2
  have hjb : pt (z j) ∈ sBall (pt 0) ε := by
    rw [← htj]
    exact h4 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  have hjA : pt (z j) ∈ half \ Past A s := by
    refine ⟨half_mem.2 (hzH j), ?_⟩
    rintro ⟨x, hx, e⟩
    have h5 : x ∈ A.times (pt (z j)) := ⟨⟨hx.1, hx.2.trans hsI.2⟩, e⟩
    rw [hone j, mem_singleton_iff] at h5
    linarith [hx.2]
  have hnj : pt (z j) ∉ Sv (Past A s) pole := fun h => by
    rw [P.sv s hsI] at h
    have hpb : pole ∉ Past b (Q s) := fun h' => by rw [sv_empty h'] at h; exact h
    unfold Sv activeRegion at h
    rw [ite_eq_right hpb] at h
    rw [trace_zero b (P.mapsQ hsI)] at h2
    exact disjoint_left.1 (h2 _ ⟨pt (z j), h.1, rfl⟩ h.2) (mem_connectedComponentIn h.1) hjb
  have hsurv : A.survivor half pole s = Sv (Past A s) pole := by
    show activeRegion half pole _ = _
    rw [hpast]
  have hV : IsComp (A.remaining half s) (connectedComponentIn (half \ Past A s) (pt (z j))) := by
    refine ⟨pt (z j), ?_, ?_⟩
    · unfold Curve.remaining; rw [hpast]; exact hjA
    · unfold Curve.remaining; rw [hpast]
  have hmem := mem_connectedComponentIn hjA
  have h6 := s6 s ⟨hsI.1, hs1⟩ _ hV fun e => hnj (by rw [← hsurv, ← e]; exact hmem)
  have h7 : A.firstTime {pt (z j)} ≤ A.lastIn (connectedComponentIn (half \ Past A s) (pt (z j))) :=
    le_csSup (bddAbove_Icc.mono fun _ h => h.1) ⟨(first_mem (hd.1 j)).1, by rw [htj]; exact hmem⟩
  have h8 : A.firstIn (A.survivor half pole s) ≤ A.firstTime {pt (z i)} :=
    csInf_le (bddBelow_Icc.mono fun _ h => h.1) ⟨(first_mem (hd.1 i)).1, by rw [hti, hsurv]; exact hsv⟩
  linarith

/-- The chord of the bare field. -/
theorem bare_chord (hK : narrow K) : ∀ᵐ f ∂Word.bare.field K, EndScreen (graphPath K .bare f) ∧ (graphPath K .bare f).run 0 = pt 0 := by
  have hl := N15_6.hasLawOn_graphPath (k := K) (by linarith [hK.1]) N1_3.ordered_bare
  have h1 := (n15_1 K hK.1).1 .bare N1_3.bare_ready
  rw [← hl.2] at h1
  filter_upwards [ae_of_ae_map hl.1 h1] with f h2
  obtain ⟨-, h3, h4⟩ := h2.2 fun s => by
    have : Word.bare.cum s 0 = 0 := by cases s <;> exact Finset.sum_eq_zero fun i _ => i.elim0
    rw [this]
    refine ⟨by norm_num, ?_⟩
    unfold avoid; linarith [hK.1]
  have h5 : (0:ℝ) ∈ (graphPath K .bare f).times (pt 0) := by rw [h4]; rfl
  exact ⟨h3, h5.2⟩

/-- **The filling of the bare field is at `0` at its start only.** -/
theorem bare_zero (hK : narrow K) (hG : Fill K G) : ∀ᵐ f ∂Word.bare.field K, (G f).times (pt 0) = {0} := by
  obtain ⟨z, hz⟩ := N48_1Fin.exists_inHalf
  filter_upwards [bare_chord hK, hG.shape, hG.pole, hG.dense z hz] with f h1 h2 h3 h4
  have hx : pole ∈ (G f).trace := by rw [h2.2.2.2.1]; exact N1_1.pole_mem_closure_half
  have h0 : pole ≠ (G f).start := by rw [h2.1]; exact OnePoint.infty_ne_coe _
  obtain ⟨Q, hQ⟩ := (projects_iff hx h0).1 h3
  rw [first_eq h2.2.2.1] at hQ
  exact zero_once hz h2 h4 hQ h1.2 h1.1

/-! ### The reversed graph -/

/-- **The reversed curve in the clock of the curve.** -/
theorem rev_run {A : Curve} (h : A.start ≠ A.finish) :
    ∃ e : I ≃o I, ∀ t : I, ((A.map exchange).rev).run (e t) = exchange (A.run (1 - t)) := by
  have hinj : Function.Injective exchange := fun x y e => by rw [← N3_2.exchange_exchange x, e, N3_2.exchange_exchange]
  have cE : Continuous exchange := N17_2Rev.continuous_exchange
  have nA := rep_nc h
  have n1 : NC (exchange ∘ A.run) := fun a ha b hb hab => by
    obtain ⟨t, h1, h2⟩ := nA a ha b hb hab
    exact ⟨t, h1, fun e => h2 (hinj e)⟩
  obtain ⟨e₁, h1⟩ := run_iso (cE.comp (N36_2Fin.cont A)).continuousOn n1
  set c := A.map exchange with hc
  have h1' : ∀ t : I, c.run (e₁ t) = exchange (A.run t) := h1
  have hce : c.start ≠ c.finish := fun e => by
    have h2 := h1' 0
    have h3 := h1' 1
    rw [map_bot e₁ |> fun h => (show e₁ 0 = 0 from h)] at h2
    rw [map_top e₁ |> fun h => (show e₁ 1 = 1 from h)] at h3
    exact h (hinj (h2.symm.trans (e.trans h3)))
  have nc := rep_nc hce
  have n2 : NC fun s => c.run (1 + (0-1)*s) := fun a ha b hb hab => by
    by_contra hn
    push Not at hn
    obtain ⟨t, h2, h3⟩ := nc (1-b) ⟨by linarith [hb.2], by linarith [hb.1]⟩ (1-a) ⟨by linarith [ha.2], by linarith [ha.1]⟩ (by linarith)
    have h4 := hn (1-t) ⟨by linarith [h2.2], by linarith [h2.1]⟩
    have h5 := hn b ⟨hab.le, le_rfl⟩
    refine h3 ?_
    rw [show 1 + (0-1)*(1-t) = t by ring] at h4
    rw [show 1 + (0-1)*b = 1-b by ring] at h5
    rw [h4, h5]
  obtain ⟨e₂, h2⟩ := run_iso (F := fun s => c.run (1 + (0-1)*s)) (by
    exact ((N36_2Fin.cont c).comp (by fun_prop)).continuousOn) n2
  have hm : StrictMono fun t : I => unitInterval.symm (e₁ (unitInterval.symm t)) := fun s t hst => by
    have h3 : unitInterval.symm t < unitInterval.symm s := unitInterval.symm_lt_symm.2 hst
    exact unitInterval.symm_lt_symm.2 (e₁.strictMono h3)
  have hs : Function.Surjective fun t : I => unitInterval.symm (e₁ (unitInterval.symm t)) := fun y =>
    ⟨unitInterval.symm (e₁.symm (unitInterval.symm y)), by simp⟩
  refine ⟨(hm.orderIsoOfSurjective _ hs).trans e₂, fun t => ?_⟩
  show (Curve.ofFun fun s => c.run (1 + (0-1)*s)).run (e₂ (unitInterval.symm (e₁ (unitInterval.symm t)))) = _
  rw [h2]
  have h3 : 1 + (0-1) * ((unitInterval.symm (e₁ (unitInterval.symm t)) : I) : ℝ) = (e₁ (unitInterval.symm t) : I) := by
    rw [unitInterval.coe_symm_eq]; ring
  rw [h3, h1', unitInterval.coe_symm_eq]

/-- **The reversed graph in the clock of the filling.** -/
theorem pair_run {g : HField} (h : Shape (G (reverseSigned K g))) :
    ∃ e : I ≃o I, ∀ t : I, (pairG K G g).run (e t) = exchange ((G (reverseSigned K g)).run (1 - t)) :=
  rev_run (by rw [h.1, h.2.1]; exact fun e => OnePoint.infty_ne_coe _ e.symm)

/-- An almost sure property of the bare field, read at the critical pair. -/
theorem to_pair (hK : narrow K) {p : HField → Prop} (h : ∀ᵐ f ∂Word.bare.field K, p f) : ∀ᵐ g ∂JJ K, p (reverseSigned K g) := by
  have hT := (N48_1Fin.meas_revSigned K).aemeasurable (μ := JJ K)
  rw [← N48_1Fin.law_rev' (by linarith [hK.1])] at h
  exact ae_of_ae_map hT h

/-- **Step `EndStep`.** -/
theorem endStep : EndStep := by
  intro K G hK hG
  filter_upwards [to_pair hK hG.shape, to_pair hK (bare_zero hK hG)] with g h1 h2
  obtain ⟨e, he⟩ := pair_run h1
  have e1 : ((e 1 : I) : ℝ) = 1 := congrArg Subtype.val (map_top e)
  refine Subset.antisymm (fun r hr => ?_) (singleton_subset_iff.2 ⟨⟨zero_le_one, le_rfl⟩, ?_⟩)
  · set t := e.symm ⟨r, hr.1⟩ with ht
    have h3 := he t
    rw [show ((e t : I) : ℝ) = r by rw [ht, e.apply_symm_apply], hr.2] at h3
    have h4 : (G (reverseSigned K g)).run (1 - t) = pt 0 := by
      rw [← N3_2.exchange_exchange ((G (reverseSigned K g)).run (1 - t)), ← h3, N17_2Ends.exchange_pole]
    have h5 : (1 - (t:ℝ)) ∈ (G (reverseSigned K g)).times (pt 0) := ⟨⟨by linarith [t.2.2], by linarith [t.2.1]⟩, h4⟩
    rw [h2, mem_singleton_iff] at h5
    have h6 : t = 1 := Subtype.ext (by show (t:ℝ) = 1; linarith)
    have h7 : e t = ⟨r, hr.1⟩ := e.apply_symm_apply _
    rw [h6] at h7
    exact (congrArg Subtype.val h7).symm.trans e1
  · have h3 := he 1
    rw [e1] at h3
    rw [h3, show (1:ℝ) - ((1:I):ℝ) = 0 by simp, show (G (reverseSigned K g)).run 0 = pt 0 from h1.1, N17_2Ends.exchange_pt_zero]

end IGBlueprint.Lib.N48_3Fin
