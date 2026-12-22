import IGBlueprint.Lib.N40_2RepLoc

/-!
# Node 40.2, repaired form: the origin ray under a slide far from a window (end)

`origin_slide`: let the function `f` be supported off the closure of the window `V`. Almost surely the origin ray of the slid
field agrees until its exit from `V` with the origin ray of the field, up to the integer by which the fields differ on `V`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_2Rep
open IGBlueprint IGBlueprint.Lib LQGMetric LQGMetric.MarkovZB
open IGBlueprint.Lib.N22_1Fin (SamePast Leaves slide)
open IGBlueprint.Lib.N25_1Fin

variable {r : ℝ} {f : ℂ → ℝ} {V O W : Window} {K : Set ℂ} {a a' e e' : PlaneRay} {t t' : ℝ}

/-- Continuous rays with the same coordinates at rational times are equal. -/
theorem ray_eq_of_rat (h : a ∈ N22_1Fin.Good) (h' : a' ∈ N22_1Fin.Good) (hU : ∀ q : ℚ, a.U q = a'.U q)
    (hX : ∀ q : ℚ, a.X q = a'.X q) (hη : ∀ q : ℚ, a.η q = a'.η q) : a = a' := by
  have e1 : a.U = a'.U := DenseRange.equalizer Rat.denseRange_cast h.1 h'.1 (funext hU)
  have e2 : a.X = a'.X := DenseRange.equalizer Rat.denseRange_cast h.2.2 h'.2.2 (funext hX)
  have e3 : a.η = a'.η := DenseRange.equalizer Rat.denseRange_cast h.2.1 h'.2.1 (funext hη)
  obtain ⟨_, _, _⟩ := a; obtain ⟨_, _, _⟩ := a'; simp_all

theorem good_addIndex (h : a ∈ N22_1Fin.Good) (i : ℤ) : a.addIndex i ∈ N22_1Fin.Good :=
  ⟨h.1.add continuous_const, h.2.1, h.2.2⟩

theorem good_abs (h : a ∈ N22_1Fin.Good) (t : ℝ) : a.absolute t ∈ N22_1Fin.Good :=
  ⟨h.1.comp (continuous_const.min continuous_id), h.2.1.comp (continuous_const.min continuous_id),
    h.2.2.comp (continuous_const.min continuous_id)⟩

/-- Two rays with the same lifted data until the exit from `W` agree up to the difference of the integers. -/
theorem past_of_stopped {n n' m : ℤ} (hl : Leaves W e) (hl' : Leaves W e') (hn : n' = n + m)
    (h : (e'.addIndex n').absolute (e'.exitTime W) = (e.addIndex n).absolute (e.exitTime W)) :
    SamePast e' (e.addIndex (-m)) (e.exitTime W) := by
  have h1 := SamePast.absolute (e.addIndex n) (e.exitTime W)
  have h1' := SamePast.absolute (e'.addIndex n') (e'.exitTime W)
  have t1 : ((e.addIndex n).absolute (e.exitTime W)).exitTime W = e.exitTime W :=
    N22_1Fin.exitTime_congr (a := e.addIndex n) h1 (V := W) (show Leaves W (e.addIndex n) from hl) le_rfl
  have t2 : ((e'.addIndex n').absolute (e'.exitTime W)).exitTime W = e'.exitTime W :=
    N22_1Fin.exitTime_congr (a := e'.addIndex n') h1' (V := W) (show Leaves W (e'.addIndex n') from hl') le_rfl
  have ht : e'.exitTime W = e.exitTime W := by rw [← t2, h, t1]
  rw [h, ht] at h1'
  refine ⟨fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · have k1 : e.U s + n * fullTurn = _ := h1.U hs
    have k2 : e'.U s + n' * fullTurn = _ := h1'.U hs
    show e'.U s = e.U s + ((-m : ℤ) : ℝ) * fullTurn
    have k3 := k2.trans k1.symm
    rw [hn] at k3
    push_cast at k3 ⊢; linarith
  · exact (h1'.X hs).trans (h1.X hs).symm
  · exact (h1'.η hs).trans (h1.η hs).symm

/-- **The origin ray under a slide.** -/
theorem origin_slide {p : Seed} (hp : p.good) (hq : p.q < 4) (θ : ℝ) (hV : exitWindow V ⊤)
    (f : zsSub ((closure (points V))ᶜ : Set ℂ)) :
    ∀ᵐ x ∂wpField p.r, ∀ m : ℤ,
      (slide (regular ⊤ f.1) x).rep = shift (x.rep + regular ⊤ f.1) (-(m * p.r)) →
      SamePast (originRay p θ (slide (regular ⊤ f.1) x).rep) ((originRay p θ x.rep).addIndex (-m))
        ((originRay p θ x.rep).exitTime V) := by
  have hr : 0 < p.r := N21_3Fin.r_pos hp
  have hprob := (N22_1Fin.isWPField_wpField hr).1
  set c := θ * p.σ with hc
  have hfc : Continuous f.1 := f.2.1.continuous
  let O : Window := ⟨(tsupport f.1)ᶜ, (isClosed_tsupport _).isOpen_compl⟩
  have hVO : closure (points V) ⊆ points O := fun z hz h => f.2.2.2 h hz
  have h0O : (0 : ℂ) ∈ points O := hVO (subset_closure hV.1)
  have hOn : (points O).Nonempty := ⟨0, h0O⟩
  have hfO : ∀ z ∈ points O, f.1 z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport hz
  choose N hN using fun x : WPField p.r => exists_turn_loc hr hOn x.rep
  obtain ⟨W, hW⟩ := exists_wins h0O
  have hE := entLaws_of N27_3K8.h21 hp
  have hF := planeVersion_spec hp hq
  have hS := originRay_spec hp hq θ
  -- the unlifted ray
  let e : WPField p.r → PlaneRay := fun x => planeVersion p (x.raise c)
  have hem : Measurable e := hF.1.comp (N29_1.measurable_modField_raise hr c)
  have hlaw : HasLawOn (wpField p.r) (fun x => (e x, reduceField p.r (moveField ⊤ 0 c x.rep))) (entrance p) := by
    have e1 : (fun x : WPField p.r => (e x, reduceField p.r (moveField ⊤ 0 c x.rep))) =
        (fun y => (planeVersion p y, y)) ∘ fun x => x.raise c := by
      funext x
      show (_, reduceField p.r (moveField ⊤ 0 c x.rep)) = _
      rw [N29_1.moveField_plane_zero]; rfl
    have h1 := N29_1.measurable_modField_raise hr c
    have h2 : Measurable fun y : WPField p.r => (planeVersion p y, y) := hF.1.prodMk measurable_id
    rw [e1]
    refine ⟨(h2.comp h1).aemeasurable, ?_⟩
    rw [← Measure.map_map h2 h1, N29_1.wpField_map_raise hp c, ← N29_2Closed.entrance_eq_map hp hF]
  have hio (x : WPField p.r) : ∃ i : ℤ, originRay p θ x.rep = (e x).addIndex i := ⟨_, rfl⟩
  have hal : ∀ᵐ x ∂wpField p.r, ∃ i : ℤ, ((e x).addIndex i).aligned p (moveField ⊤ 0 c x.rep) ∧
      (originRay p θ x.rep).sequence = ((e x).addIndex i).sequence := by
    filter_upwards [hS.2] with x hx
    refine ⟨_, ?_, rfl⟩
    rw [N29_1.moveField_plane_zero]; exact hx
  have hfull : ∀ᵐ x ∂wpField p.r, Full (e x) := by
    have h1 := hE.full
    rw [← hlaw.2] at h1
    exact ae_of_ae_map hlaw.1 h1
  have hγ : AEMeasurable (fun x : WPField p.r => (originRay p θ x.rep).sequence) (wpField p.r) := by
    refine aemeasurable_pi_iff.2 fun n => ((measurable_cutRay (W := exhauster ⊤ n)).comp_aemeasurable hS.1).congr ?_
    filter_upwards [hfull] with x hx
    obtain ⟨i, hi⟩ := hio x
    refine cutRay_eq (e := originRay p θ x.rep) ?_
    rw [hi]; exact good_addIndex hx.st.1 _
  obtain ⟨S, -, hS2, -, hS4⟩ := rayLoc_plane hp hE.pres hE.full hE.ray
    (fdPlane hr (N21_2.measurable_rep hr) (N30_3FinSh.plane_law hr).symm) hγ hlaw hal h0O hW hN
  obtain ⟨k, hk⟩ := hW.cover (closure (points V)) hV.2.2.1 hV.2.1.closure (subset_closure hV.1)
    fun w hw => by rw [add_zero]; exact hVO hw
  -- the stopped ray is known from the field in the window
  have hH : observed (ModField.rep : WPField p.r → PlaneField) ≤ ModField.instMeasurableSpace :=
    (N21_2.measurable_rep hr).comap_le
  have hO : sees (Background.plane p.r) ModField.rep O ≤ observed (ModField.rep : WPField p.r → PlaneField) :=
    (fdPlane hr (N21_2.measurable_rep hr) (N30_3FinSh.plane_law hr).symm).le O le_top
  have hT := (hS4 k).mono (com_le_com (sup_le (le_com_of_locS hO hH (hS2 k)
    ((hS2 k).1.trans (N40_2RepGrm.ambient_le hr))) le_com)) le_rfl
  set T : WPField p.r → PlaneRay := fun x => (Ray.stop ⊤ (W k) (originRay p θ x.rep).sequence).addIndex (N x) with hTd
  have hinv : ∀ B, MeasurableSet[sees (Background.plane p.r) ModField.rep O] B →
      ∀ x : WPField p.r, slide (regular ⊤ f.1) x ∈ B ↔ x ∈ B := by
    rintro _ ⟨A, -, rfl⟩ x
    exact Iff.of_eq (congrArg (· ∈ A) (localize_slide hr hOn hfc hfO x))
  have hfix {g : PlaneRay → ℝ} (hg : Measurable g) :
      ∀ᵐ x ∂wpField p.r, g (T (slide (regular ⊤ f.1) x)) = g (T x) :=
    com_fix (fun q h => slide_ae hr f h) hinv (hg.comp hT)
  have hU := ae_all_iff.2 fun q : ℚ => hfix (N22_1Fin.measurable_rayU q)
  have hX := ae_all_iff.2 fun q : ℚ => hfix (N22_1Fin.measurable_rayX q)
  have h1 := ae_all_iff.2 fun q : ℚ => hfix (Complex.measurable_re.comp (N22_1Fin.measurable_rayη q))
  have h2 := ae_all_iff.2 fun q : ℚ => hfix (Complex.measurable_im.comp (N22_1Fin.measurable_rayη q))
  filter_upwards [hU, hX, h1, h2, hfull, slide_ae hr f hfull] with x k1 k2 k3 k4 k5 k6 m hm
  have hWc : IsCompact (closure (points (W k))) := hW.cpt k
  obtain ⟨i, hi⟩ := hio x
  obtain ⟨i', hi'⟩ := hio (slide (regular ⊤ f.1) x)
  have t1 : T x = ((originRay p θ x.rep).addIndex (N x)).absolute ((originRay p θ x.rep).exitTime (W k)) := by
    show (Ray.stop ⊤ (W k) (originRay p θ x.rep).sequence).addIndex (N x) = _
    rw [hi, stop_plane k5 _ _ (hW.zero k) hWc, addIndex_addIndex]; rfl
  have t2 : T (slide (regular ⊤ f.1) x) = ((originRay p θ (slide (regular ⊤ f.1) x).rep).addIndex
      (N (slide (regular ⊤ f.1) x))).absolute ((originRay p θ (slide (regular ⊤ f.1) x).rep).exitTime (W k)) := by
    show (Ray.stop ⊤ (W k) (originRay p θ (slide (regular ⊤ f.1) x).rep).sequence).addIndex _ = _
    rw [hi', stop_plane k6 _ _ (hW.zero k) hWc, addIndex_addIndex]; rfl
  have g1 : T x ∈ N22_1Fin.Good := by rw [t1, hi]; exact good_abs (good_addIndex (good_addIndex k5.st.1 _) _) _
  have g2 : T (slide (regular ⊤ f.1) x) ∈ N22_1Fin.Good := by
    rw [t2, hi']; exact good_abs (good_addIndex (good_addIndex k6.st.1 _) _) _
  have h3 := ray_eq_of_rat g2 g1 k1 k2 fun q => Complex.ext (k3 q) (k4 q)
  rw [t1, t2] at h3
  have l1 : Leaves (W k) (originRay p θ x.rep) := by rw [hi]; exact k5.lv _ (hW.zero k) hWc
  have l2 : Leaves (W k) (originRay p θ (slide (regular ⊤ f.1) x).rep) := by rw [hi']; exact k6.lv _ (hW.zero k) hWc
  refine (past_of_stopped l1 l2 (turn_slide hr hOn hfc hfO hN hm) h3).mono ?_
  have ht : Tendsto (originRay p θ x.rep).η atBot (𝓝 0) := by rw [hi]; exact (show Tendsto (e x).η atBot (𝓝 0) from N22_1Fin.Starts.tendsto k5.st)
  exact N22_1Fin.exitTime_le hV.1 ht fun h => l1.1 (hk (subset_closure h))

end IGBlueprint.Lib.N40_2Rep
