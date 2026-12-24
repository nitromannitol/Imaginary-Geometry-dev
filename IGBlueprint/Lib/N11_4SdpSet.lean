import IGBlueprint.Lib.N11_4SdpDir
import IGBlueprint.Lib.N11_4CardM

/-!
# Node 11.4, the departure of a walk: the Borel set of the good views

The middle and the first walk are read back from the view (`resX`, `resY`). `goodV G`: the views of the pairs of `G`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4Sdp

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Sdj
open IGBlueprint.Lib.N11_4Sde

local notation "I" => unitInterval

variable {A : Scheme} {Φ : Strand A} {x y : Curve}

def resX (v : View) : Curve := restoreCurve v.1.1 v.2.1
def resY (i : Bool) (v : View) : Curve := if i then default else restoreCurve v.1.2 v.2.2

theorem meas_resX : Measurable resX := N11_4Rdr.meas_restoreCurve measurable_fst.fst measurable_snd.fst
theorem meas_resY (i : Bool) : Measurable (resY i) := by
  unfold resY
  split_ifs
  · exact measurable_const
  · exact N11_4Rdr.meas_restoreCurve measurable_fst.snd measurable_snd.snd

/-- The first walk is read back from its record and its missing ends. -/
theorem back_y (H : Geo Φ) (hi : Φ.i = false) (hy : Before Φ y) : restoreCurve (Φ.seen y).1 (Φ.seen y).2 = y := by
  obtain ⟨t, w, T, K, lt⟩ := all_times H.first (Φ := fst₁ Φ) first_before (first_test (hy hi))
  have cr := N11_3Fin.run_cont y
  have sy : y.Simple := (hy hi).1
  obtain ⟨r1, r2⟩ := read_chord (Φ := fst₁ Φ) (g := Φ.C.wCut Φ.p Φ.L Φ.D Φ.s true) (fun e => rfl) H.first sy K
  have s0 : Φ.seen y = read₁ (Φ.C.wCut Φ.p Φ.L Φ.D Φ.s true) y := by unfold Strand.seen; rw [hi]; rfl
  have cb : ContinuousOn (dir true .bottom y.run) I := dir_cont cr
  have mσ := (K .bottom).memσ
  have mβ : 1 - t .top ∈ I := (K .bottom).memβ
  have mt : t .top ∈ I := (K .top).memσ
  have hle : t .bottom ≤ 1 - t .top := by
    have h1 := lt .bottom
    have h2 := (T .bottom).at_.le.2
    have h3 := (T .top).at_.le.2
    change w .bottom < 1 - w .top at h1
    linarith
  have e3 : (seg (dir true .top y.run) 0 (t .top)).rev = seg (dir true .bottom y.run) (1 - t .top) 1 := by
    rw [seg_rev (dir_cont cr) I0 mt]
    have h2 := dir_oth true .bottom y.run
    show seg (dir true (oth .bottom) y.run) _ _ = _
    rw [← h2, seg_flip]
    norm_num
  rw [s0]
  show ((N14_1.cutToRead .bottom _ y).join (N14_1.centralRecordRead _ y)).join (N14_1.cutToRead .top _ y).rev = y
  have k1 : N14_1.cutToRead .bottom (Φ.C.wCut Φ.p Φ.L Φ.D Φ.s true .bottom) y = seg (dir true .bottom y.run) 0 (t .bottom) := r2 .bottom
  have k2 : N14_1.cutToRead .top (Φ.C.wCut Φ.p Φ.L Φ.D Φ.s true .top) y = seg (dir true .top y.run) 0 (t .top) := r2 .top
  have k3 : N14_1.centralRecordRead (Φ.C.wCut Φ.p Φ.L Φ.D Φ.s true) y = seg (dir true .bottom y.run) (t .bottom) (1 - t .top) := r1
  rw [k1, k2, k3, e3, seg_join' cb I0 mβ ⟨mσ.1, hle⟩, seg_join' cb I0 I1 mβ]
  exact (out_true .bottom y).symm

/-- The views of the pairs of `G`. -/
def goodV (Φ : Strand A) (G : Set (Curve × Curve)) : Set View :=
  {v | resX v ∈ Φ.mids false ∧ Before Φ (resY Φ.i v) ∧ (resX v, resY Φ.i v) ∈ G ∧
    read₁ (Φ.C.mCut Φ.L Φ.D false) (resX v) = (v.1.1, v.2.1) ∧ Φ.seen (resY Φ.i v) = (v.1.2, v.2.2)}

theorem mCut_closed (hv : ∀ e, (A e).valid Φ.p e Φ.L) (e : End) : IsClosed (Φ.C.mCut Φ.L Φ.D false e) :=
  N11_4Rdn.gate_closed ((hv e).1 (Φ.C.i e)).1 _ _

theorem meas_goodV (H : Geo Φ) {G : Set (Curve × Curve)} (mG : MeasurableSet G) : MeasurableSet (goodV Φ G) := by
  have mx := meas_resX
  have my := meas_resY Φ.i
  refine (mx (N11_4.measurableSet_mTest H.val Φ.C false false)).inter ((my (meas_before H.val)).inter ((mx.prodMk my mG).inter
    ((measurableSet_eq_fun ((measurable_read₁ _ (mCut_closed H.val)).comp mx) (measurable_fst.fst.prodMk measurable_snd.fst)).inter
      (measurableSet_eq_fun ((meas_seen H.val).comp my) (measurable_fst.snd.prodMk measurable_snd.snd)))))

theorem read_mid (hx : x.Simple) : read₁ (Φ.C.mCut Φ.L Φ.D false) x = (Φ.C.middle Φ.L Φ.D false x, Φ.C.missing Φ.L Φ.D false x) :=
  Prod.ext (N14_1.centralRecordRead_eq _ hx) (funext fun e => N14_1.cutToRead_eq e _ hx)

/-- A good view is the view of what is read back. -/
theorem view_good {G : Set (Curve × Curve)} {v : View} (hv : v ∈ goodV Φ G) : Φ.view (resX v) (resY Φ.i v) = v := by
  obtain ⟨h1, -, -, h4, h5⟩ := hv
  rw [read_mid h1.1.2.1] at h4
  have a1 := congrArg Prod.fst h4
  have a2 := congrArg Prod.snd h4
  have b1 := congrArg Prod.fst h5
  have b2 := congrArg Prod.snd h5
  exact Prod.ext (Prod.ext a1 b1) (Prod.ext a2 b2)

/-- What is read back from a view. For the first walk `y` is the dummy. -/
theorem res_view (H : Geo Φ) (hD : 40 * Φ.L < Φ.D) (hx : x ∈ Φ.mids false) (hy : Before Φ y) (hd : Φ.i = true → y = default) :
    resX (Φ.view x y) = x ∧ resY Φ.i (Φ.view x y) = y := by
  refine ⟨restore_middle H.pos H.val Φ.C hD false x hx, ?_⟩
  unfold resY
  rcases Bool.eq_false_or_eq_true Φ.i with hi | hi
  · rw [ite_eq_left hi, hd hi]
  · rw [hi, ite_eq_right Bool.false_ne_true]; exact back_y H hi hy

theorem mem_goodV (H : Geo Φ) (hD : 40 * Φ.L < Φ.D) {G : Set (Curve × Curve)} (hx : x ∈ Φ.mids false) (hy : Before Φ y)
    (hd : Φ.i = true → y = default) (hG : (x, y) ∈ G) : Φ.view x y ∈ goodV Φ G := by
  obtain ⟨h1, h2⟩ := res_view H hD hx hy hd
  show resX _ ∈ _ ∧ Before Φ (resY _ _) ∧ (resX _, resY _ _) ∈ G ∧ read₁ _ (resX _) = _ ∧ Φ.seen (resY _ _) = _
  rw [h1, h2]
  exact ⟨hx, hy, hG, read_mid hx.1.2.1, rfl⟩

/-- Almost every first walk is good; for the first walk itself it is the dummy. -/
theorem pre_good (H : Geo Φ) (x : Curve) : ∀ᵐ y ∂Φ.pre x, Before Φ y ∧ (Φ.i = true → y = default) := by
  unfold Strand.pre
  rcases Bool.eq_false_or_eq_true Φ.i with hi | hi
  · rw [ite_eq_left hi]
    have h : ∀ᵐ y : Curve ∂Measure.dirac default, y = default :=
      (ae_dirac_iff (measurableSet_eq_fun measurable_id measurable_const)).2 rfl
    refine h.mono fun y hy => ?_
    exact ⟨fun h => (Bool.false_ne_true (hi.symm.trans h).symm).elim, fun _ => hy⟩
  · rw [hi, ite_eq_right Bool.false_ne_true]
    unfold firstLaw
    refine (ae_restrict_mem (measurableSet_firstTest H.val Φ.C Φ.s)).mono fun y hy => ?_
    exact ⟨fun _ => hy, fun h => by cases h⟩

end IGBlueprint.Lib.N11_4Sdp
