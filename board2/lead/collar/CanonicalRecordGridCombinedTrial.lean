import IGBlueprint.Lib.N4_1ProtectedRecord
import IGBlueprint.Lib.N4_1RecordForceGeometry
import IGBlueprint.Lib.N4_1ClosedStageForce
import IGBlueprint.Lib.N4_1CanonicalPairProfile
import IGBlueprint.Lib.N4_1AmbientRecordPointTarget
import IGBlueprint.Geometry
import Mathlib.Topology.MetricSpace.Thickening
import IGBlueprint.Lib.N4_1AmbientFlowMeasurable
import IGBlueprint.Lib.N4_1PassiveAnchorRead
import IGBlueprint.Lib.N4_1GeneratedRecordProtection


set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Complex QuantumZipper InteractingSLE IGBlueprint Classical
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N4_1Cut

/-- Restore the force coordinates of the generated record from the
actual recorded driver and the original force labels. -/
def recordForceStage (w : Word) (a : Stage) : Stage :=
  ⟨⟨a.W,fun side i =>
    match side with
    | .left => if h : i<w.left.length then recordLeft (w.xL ⟨i,h⟩) a.W else fun _=>0
    | .right => if h : i<w.right.length then recordRight (w.xR ⟨i,h⟩) a.W else fun _=>0,
    a.life⟩,a.η⟩

@[simp] theorem recordForceStage_W (w : Word) (a : Stage) : (recordForceStage w a).W=a.W := rfl
@[simp] theorem recordForceStage_life (w : Word) (a : Stage) : (recordForceStage w a).life=a.life := rfl
@[simp] theorem recordForceStage_eta (w : Word) (a : Stage) : (recordForceStage w a).η=a.η := rfl

theorem recordForceStage_left (w : Word) (a : Stage) (i : Fin w.left.length) :
    (recordForceStage w a).toDrive.left w i=recordLeft (w.xL i) a.W := by
  unfold recordForceStage Drive.left
  simp only [Stage.toDrive]
  rw [dif_pos i.isLt]

theorem recordForceStage_right (w : Word) (a : Stage) (i : Fin w.right.length) :
    (recordForceStage w a).toDrive.right w i=recordRight (w.xR i) a.W := by
  unfold recordForceStage Drive.right
  simp only [Stage.toDrive]
  rw [dif_pos i.isLt]

theorem recordForceStage_generated {w : Word} {a : Stage} (ha : a.generated) :
    (recordForceStage w a).generated := ha

theorem recordForceStage_path (w : Word) (a : Stage) :
    (recordForceStage w a).path=a.path := path_congr rfl rfl

/-- The full original driver determines the force data at the
closed observation, including both endpoints and every merged mark. -/
theorem recordForceStage_actual_prefix {q : ℝ} {w : Word} {a b : Stage} {β : ℝ≥0 → ℝ}
    (hf : a.toDrive.frozen w)
    (hp : IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR a.W
      (fun i => a.toDrive.left w i) (fun i => a.toDrive.right w i) β a.life)
    {T : ℝ≥0} (hT : 0<T) (hTl : (T:ℝ≥0∞)≤a.life)
    (hWb : Continuous b.W) (he : EqOn b.W a.W (Icc 0 T)) :
    (∀ i, EqOn ((recordForceStage w b).toDrive.left w i) (a.toDrive.left w i) (Icc 0 T)) ∧
      (∀ i, EqOn ((recordForceStage w b).toDrive.right w i) (a.toDrive.right w i) (Icc 0 T)) := by
  obtain ⟨hL,hR⟩ := stopped_force_read hp hf.1 (fun i => hf.2.1 _ _) (fun i => hf.2.1 _ _) hT hTl hWb he
  exact ⟨fun i t ht => by rw [recordForceStage_left]; exact (hL i ht).symm,
    fun i t ht => by rw [recordForceStage_right]; exact (hR i ht).symm⟩


/-- The canonical force read has ordered coordinates, including
coincident marks, for every finite time of any continuous driver. -/
theorem recordForceStage_ordered {w : Word} {a : Stage} (hw : w.ordered)
    (hW : Continuous a.W) (T : ℝ≥0) :
    let b := recordForceStage w a
    (b.reword w T).ordered ∧
      (∀ i,b.toDrive.left w i T≤b.W T) ∧
      (∀ i,b.W T≤b.toDrive.right w i T) := by
  intro b
  let W := Ito.rpath a.W
  have hWc : Continuous W := hW.comp continuous_real_toNNReal
  have hLa : Antitone (fun i => b.toDrive.left w i T) := by
    intro i j hij
    change (recordForceStage w a).toDrive.left w j T≤(recordForceStage w a).toDrive.left w i T
    rw [recordForceStage_left,recordForceStage_left]
    unfold recordLeft
    exact neg_le_neg (MartChar.RealFlow.rightImg_mono_index hWc.neg T.coe_nonneg
      (neg_le_neg (hw.1 hij)))
  have hRa : Monotone (fun i => b.toDrive.right w i T) := by
    intro i j hij
    change (recordForceStage w a).toDrive.right w i T≤(recordForceStage w a).toDrive.right w j T
    rw [recordForceStage_right,recordForceStage_right]
    unfold recordRight
    exact MartChar.RealFlow.rightImg_mono_index hWc T.coe_nonneg (hw.2.2.1 hij)
  have hL (i : Fin w.left.length) : b.toDrive.left w i T≤b.W T := by
    rw [recordForceStage_left,recordForceStage_W]
    unfold recordLeft
    have h := MartChar.RealFlow.le_rightImg hWc.neg (-w.xL i) T.coe_nonneg
    change -W T≤_ at h
    have ht : W T=a.W T := by simp [W,Ito.rpath]
    rw [ht] at h
    exact neg_le.mp h
  have hR (i : Fin w.right.length) : b.W T≤b.toDrive.right w i T := by
    rw [recordForceStage_right,recordForceStage_W]
    unfold recordRight
    simpa only [W,Ito.rpath,Real.toNNReal_coe] using (MartChar.RealFlow.le_rightImg hWc (w.xR i) T.coe_nonneg)
  refine ⟨⟨?_,?_,?_,?_⟩,hL,hR⟩
  · intro i j hij
    simp_rw [N15_1M.xL_rw]
    exact sub_le_sub_right (hLa (show Fin.cast N15_1M.length_left_rw i≤Fin.cast N15_1M.length_left_rw j from hij)) _
  · intro i
    rw [N15_1M.xL_rw]
    exact sub_nonpos.2 (hL _)
  · intro i j hij
    simp_rw [N15_1M.xR_rw]
    exact sub_le_sub_right (hRa (show Fin.cast N15_1M.length_right_rw i≤Fin.cast N15_1M.length_right_rw j from hij)) _
  · intro i
    rw [N15_1M.xR_rw]
    exact sub_nonneg.2 (hR _)

/-- On the active physical set the original Borel mean read is
exactly the canonical original record's restarted harmonic mean. -/
theorem record_stage_active_mean {Y : Type} [MeasurableSpace Y] (q : ℝ) {w : Word} (hw : w.ordered)
    {a : Stage} (haw : Continuous a.W) {R : Y → ℝ≥0∞ × (ℝ≥0 → ℝ)} (d : Y)
    (hread : R d=(a.life,a.W)) {z : ℂ}
    (hz : z∈H\fwdHull (fun r : ℝ => a.W r.toNNReal) a.life.toNNReal) :
    ambientReferenceActiveMean q w R d z=
      ((recordForceStage w a).reword w a.life.toNNReal).mean q (fwdMap (fun r : ℝ => a.W r.toNNReal) a.life.toNNReal z)-
      chi q*(logDerivFwd (fun r : ℝ => a.W r.toNNReal) a.life.toNNReal z).im := by
  obtain ⟨hord,hL,hR⟩ := recordForceStage_ordered hw haw a.life.toNNReal
  let b := recordForceStage w a
  have h := active_stage_mean_read (q:=q) (w:=w)
    (W:=fun t (_ : Unit)=>a.W t) (VL:=fun i t (_ : Unit)=>recordLeft (w.xL i) a.W t)
    (VR:=fun i t (_ : Unit)=>recordRight (w.xR i) a.W t) (σ:=fun _=>a.life.toNNReal)
    () b haw rfl (fun i => congrFun (recordForceStage_left w a i).symm _) 
    (fun i => congrFun (recordForceStage_right w a i).symm _) hord hL hR hz
  unfold ambientReferenceActiveMean
  rw [hread]
  exact h

/-- A negative canonical Borel point correction is the actual
reconstructed-record discrepancy on the full physical outer cap. -/
theorem canonical_record_discrepancy_direct {Y : Type} [MeasurableSpace Y] {q : ℝ} {N : Nest} {A : Launch}
    (ha : A.valid N) {a : Stage} (haw : Continuous a.W) {v : Word}
    {R₁ R₂ : Y → ℝ≥0∞ × (ℝ≥0 → ℝ)} (d : Y) (hread : R₁ d=(a.life,a.W))
    {J : Set ℂ} {ψ : ℂ → ℂ} {α : ℂ → ℝ} (hJ : MapsTo (localCoord A.embed) (points N.outer.inside) J) :
    let b := recordForceStage A.word a
    let R := ambientReferenceActiveMean q v R₂ d
    ∀ z∈points N.outer.inside,
      canonicalLaunchDiscrepancy q A b a.life.toNNReal R ψ α z =
      -ambientRecordPointTarget q A.word v R₁ R₂ J ψ α (d,localCoord A.embed z) := by
  intro b R z hz
  let f := localCoord A.embed
  let W := fun r : ℝ => a.W r.toNNReal
  let T := a.life.toNNReal
  have hzH : f z∈H := (embed_pt ha hz).2
  have hWc : Continuous (R₁ d).2 := by rw [hread]; exact haw
  have h := ambient_point_target_read (q:=q) (w:=A.word) (v:=v) (W:=fun t d => (R₁ d).2 t)
    (V:=fun t d => (R₂ d).2 t) (WL:=fun i t d => recordLeft (A.word.xL i) (R₁ d).2 t)
    (WR:=fun i t d => recordRight (A.word.xR i) (R₁ d).2 t)
    (VL:=fun i t d => recordLeft (v.xL i) (R₂ d).2 t)
    (VR:=fun i t d => recordRight (v.xR i) (R₂ d).2 t)
    (σ:=fun d => (R₁ d).1.toNNReal) (η:=fun d => (R₂ d).1.toNNReal)
    (ψ:=ψ) (a₀:=α) d hWc (hJ hz) hzH
  unfold ambientRecordPointTarget
  rw [h]
  by_cases hk : f z∈fwdHull W T
  · have hn : d∉{d' | f z∉fwdHull (Ito.rpath (fun t => (R₁ d').2 t)) (R₁ d').1.toNNReal} := by
      intro hx
      change f z∉fwdHull (Ito.rpath (fun t => (R₁ d).2 t)) (R₁ d).1.toNNReal at hx
      rw [hread] at hx
      exact hx hk
    rw [indicator_of_notMem hn,neg_zero]
    unfold canonicalLaunchDiscrepancy
    change (if f z∈fwdHull W T then 0 else _)=0
    rw [if_pos hk]
  · have hn : d∈{d' | f z∉fwdHull (Ito.rpath (fun t => (R₁ d').2 t)) (R₁ d').1.toNNReal} := by
      change f z∉fwdHull (Ito.rpath (fun t => (R₁ d).2 t)) (R₁ d).1.toNNReal
      rw [hread]
      exact hk
    rw [indicator_of_mem hn]
    change _=-(R (ψ (f z))-ambientReferenceActiveMean q A.word R₁ d (f z)-chi q*α (f z))
    rw [record_stage_active_mean q ha.1.1 haw d hread ⟨hzH,hk⟩]
    unfold canonicalLaunchDiscrepancy
    change (if f z∈fwdHull W T then 0 else _)=_
    rw [if_neg hk]
    unfold closedLaunchMean
    simp only [b, f, recordForceStage_W]
    ring

end IGBlueprint.Lib.N4_1


end


/-! A countable measurable certificate records uniform smallness of the
active mean profile near a compact interval of surviving real boundary. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric Complex
namespace IGBlueprint.Lib.N4_1

def ambientBankStrip (a b ε : ℝ) : Set ℂ :=
  {z | a-ε<z.re ∧ z.re<b+ε ∧ 0<z.im ∧ z.im<ε}

def ambientBankCertificate (D : ℕ → ℂ) (a b : ℝ) (f : ℂ → ℝ) : Prop :=
  ∀ n : ℕ, ∃ m : ℕ, ∀ k : ℕ,
    D k∈ambientBankStrip a b (1/((m:ℝ)+1)) → |f (D k)|≤1/((n:ℝ)+1)

theorem ambient_bank_certificate_measurable_at_probes {Y : Type} [MeasurableSpace Y] {a b : Y → ℝ}
    (ha : Measurable a) (hb : Measurable b) {f : Y × ℂ → ℝ} (D : ℕ → ℂ)
    (hf : ∀ k, Measurable (fun y => f (y,D k))) :
    MeasurableSet {y | ambientBankCertificate D (a y) (b y) (fun z => f (y,z))} := by
  have hm (m k : ℕ) : MeasurableSet {y | D k∈ambientBankStrip (a y) (b y) (1/((m:ℝ)+1))} := by
    unfold ambientBankStrip
    exact (measurableSet_lt (ha.sub_const _) measurable_const).inter
      ((measurableSet_lt measurable_const (hb.add_const _)).inter
        ((measurableSet_lt (measurable_const (a:=(0:ℝ))) (measurable_const (a:=(D k).im))).inter
          (measurableSet_lt (measurable_const (a:=(D k).im)) measurable_const)))
  have hc (n m k : ℕ) : MeasurableSet {y | D k∈ambientBankStrip (a y) (b y) (1/((m:ℝ)+1)) →
      |f (y,D k)|≤1/((n:ℝ)+1)} := by
    have hbound : MeasurableSet {y | |f (y,D k)|≤1/((n:ℝ)+1)} :=
      measurableSet_le ((continuous_abs.measurable.comp (hf k))) measurable_const
    have he : {y | D k∈ambientBankStrip (a y) (b y) (1/((m:ℝ)+1)) →
        |f (y,D k)|≤1/((n:ℝ)+1)} =
        {y | D k∈ambientBankStrip (a y) (b y) (1/((m:ℝ)+1))}ᶜ ∪
          {y | |f (y,D k)|≤1/((n:ℝ)+1)} := by
      ext y
      simp only [mem_setOf_eq,mem_union,mem_compl_iff]
      tauto
    rw [he]
    exact (hm m k).compl.union hbound
  have he : {y | ambientBankCertificate D (a y) (b y) (fun z => f (y,z))}=
    ⋂ n : ℕ, ⋃ m : ℕ, ⋂ k : ℕ, {y | D k∈ambientBankStrip (a y) (b y) (1/((m:ℝ)+1)) →
      |f (y,D k)|≤1/((n:ℝ)+1)} := by
    ext y
    simp [ambientBankCertificate]
  rw [he]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m => MeasurableSet.iInter (hc n m)

theorem ambient_bank_certificate_measurable {Y : Type} [MeasurableSpace Y] {a b : Y → ℝ}
    (ha : Measurable a) (hb : Measurable b) {f : Y × ℂ → ℝ} (hf : Measurable f) (D : ℕ → ℂ) :
    MeasurableSet {y | ambientBankCertificate D (a y) (b y) (fun z => f (y,z))} :=
  ambient_bank_certificate_measurable_at_probes ha hb D (fun _ => hf.comp (measurable_id.prodMk measurable_const))

theorem ambient_bank_uniform_bound_of_limits {a b : ℝ} (hab : a≤b) {f : ℂ → ℝ}
    (hlim : ∀ x∈Icc a b, Tendsto f (𝓝[H] (x:ℂ)) (𝓝 0)) :
    ∀ n : ℕ, ∃ m : ℕ, ∀ z∈ambientBankStrip a b (1/((m:ℝ)+1)), |f z|≤1/((n:ℝ)+1) := by
  intro n
  let ε := 1/((n:ℝ)+1)
  have hε : 0<ε := by positivity
  let K : Set ℂ := Complex.ofReal '' Icc a b
  let O := ⋃ (x : ℝ) (_ : x∈Icc a b) (r : ℝ) (_ : ∀ z∈ball (x:ℂ) r∩H, |f z|≤ε), ball (x:ℂ) r
  have hKO : K⊆O := by
    rintro _ ⟨x,hx,rfl⟩
    have hh : {z | |f z|≤ε}∈𝓝[H] (x:ℂ) := by
      have h := (hlim x hx).eventually (Icc_mem_nhds (neg_lt_zero.2 hε) hε)
      exact h.mono fun z hz => abs_le.2 hz
    obtain ⟨r,hr,hsub⟩ := Metric.mem_nhdsWithin_iff.1 hh
    exact mem_iUnion.2 ⟨x,mem_iUnion.2 ⟨hx,mem_iUnion.2 ⟨r,mem_iUnion.2 ⟨hsub,mem_ball_self hr⟩⟩⟩⟩
  have hO : IsOpen O := isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball
  obtain ⟨δ,hδ,hδsub⟩ := ((isCompact_Icc : IsCompact (Icc a b)).image Complex.continuous_ofReal).exists_thickening_subset_open hO hKO
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt (show 0<δ/2 from half_pos hδ)
  refine ⟨m,fun z hk => ?_⟩
  let x := max a (min z.re b)
  have hx : x∈Icc a b := ⟨le_max_left _ _,max_le hab (min_le_right _ _)⟩
  have hzx : |z.re-x|<1/((m:ℝ)+1) := by
    unfold x
    rcases le_total z.re a with h|h
    · rw [min_eq_left (h.trans hab),max_eq_left h,abs_of_nonpos (sub_nonpos.2 h)]
      have h := hk.1
      change a-1/((m:ℝ)+1)<z.re at h
      linarith
    · rcases le_total z.re b with h'|h'
      · rw [min_eq_left h',max_eq_right h,sub_self,abs_zero]
        positivity
      · rw [min_eq_right h',max_eq_right hab,abs_of_nonneg (sub_nonneg.2 h')]
        have h := hk.2.1
        change z.re<b+1/((m:ℝ)+1) at h
        linarith
  have him : |z.im|<1/((m:ℝ)+1) := by
    rw [abs_of_pos (show 0<z.im from hk.2.2.1)]
    exact hk.2.2.2
  have hdist : dist z (x:ℂ)<δ := by
    rw [dist_eq_norm]
    have he := Complex.norm_le_abs_re_add_abs_im (z-(x:ℂ))
    simp only [sub_re,ofReal_re,sub_im,ofReal_im,sub_zero] at he
    linarith
  have hzO := hδsub (Metric.mem_thickening_iff.2 ⟨(x:ℂ),⟨x,hx,rfl⟩,hdist⟩)
  obtain ⟨x',hx',r,hr,hmem⟩ := by
    simpa only [O,mem_iUnion] using hzO
  exact hr z ⟨hmem,hk.2.2.1⟩

theorem ambient_bank_certificate_of_limits (D : ℕ → ℂ) {a b : ℝ} (hab : a≤b) {f : ℂ → ℝ}
    (hlim : ∀ x∈Icc a b, Tendsto f (𝓝[H] (x:ℂ)) (𝓝 0)) : ambientBankCertificate D a b f := by
  intro n
  obtain ⟨m,hm⟩ := ambient_bank_uniform_bound_of_limits hab hlim n
  exact ⟨m,fun k => hm (D k)⟩

theorem ambient_bank_limits_of_certificate {D : ℕ → ℂ} (hD : DenseRange D)
    {a b : ℝ} {f : ℂ → ℝ} (hcert : ambientBankCertificate D a b f)
    {x : ℝ} (hx : x∈Icc a b) {U : Set ℂ} (hU : IsOpen U) (hxU : (x:ℂ)∈U)
    (hcont : ContinuousOn f (U∩H)) :
    Tendsto f (𝓝[H] (x:ℂ)) (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨m,hm⟩ := hcert n
  let S := ambientBankStrip a b (1/((m:ℝ)+1))
  have hS : IsOpen S := (isOpen_lt continuous_const continuous_re).inter
    ((isOpen_lt continuous_re continuous_const).inter ((isOpen_lt continuous_const continuous_im).inter
      (isOpen_lt continuous_im continuous_const)))
  have hSH : S⊆H := fun z hz => hz.2.2.1
  have hS' : S∩U⊆closure ((S∩U)∩range D) := hD.open_subset_closure_inter (hS.inter hU)
  have hbound : ∀ z∈S∩U, |f z|≤1/((n:ℝ)+1) := by
    have hSub : S∩U⊆U∩H := fun z hz => ⟨hz.2,hSH hz.1⟩
    intro z hz
    have hh : EqOn (fun z => max (|f z|-1/((n:ℝ)+1)) 0) (fun _ => (0:ℝ)) ((S∩U)∩range D) := by
      rintro _ ⟨hz,⟨k,rfl⟩⟩
      exact max_eq_right (sub_nonpos.2 (hm k hz.1))
    have hc : ContinuousOn (fun z => max (|f z|-1/((n:ℝ)+1)) 0) (S∩U) :=
      continuous_max.comp_continuousOn (((hcont.mono hSub).abs.sub continuousOn_const).prodMk continuousOn_const)
    have hread := hh.of_subset_closure hc continuousOn_const inter_subset_left hS' hz
    exact sub_nonpos.1 (le_max_left _ _ |>.trans_eq hread)
  have hxstrip : {z : ℂ | a-1/((m:ℝ)+1)<z.re ∧ z.re<b+1/((m:ℝ)+1) ∧ z.im<1/((m:ℝ)+1)} ∈ 𝓝 (x:ℂ) := by
    apply ((isOpen_lt continuous_const continuous_re).inter
      ((isOpen_lt continuous_re continuous_const).inter (isOpen_lt continuous_im continuous_const))).mem_nhds
    have hpos : 0<(1:ℝ)/((m:ℝ)+1) := by positivity
    change a-1/((m:ℝ)+1)<(x:ℂ).re ∧ (x:ℂ).re<b+1/((m:ℝ)+1) ∧ (x:ℂ).im<1/((m:ℝ)+1)
    exact ⟨by simpa only [ofReal_re] using (sub_lt_self _ hpos).trans_le hx.1,
      by simpa only [ofReal_re] using hx.2.trans_lt (lt_add_of_pos_right _ hpos),by simpa only [ofReal_im] using hpos⟩
  have hxU' : U∈𝓝[H] (x:ℂ) := nhdsWithin_le_nhds (hU.mem_nhds hxU)
  filter_upwards [nhdsWithin_le_nhds hxstrip,self_mem_nhdsWithin,hxU'] with z hz hzH hzU
  have hzS : z∈S := ⟨hz.1,hz.2.1,hzH,hz.2.2⟩
  rw [Real.dist_eq,sub_zero]
  exact (hbound z ⟨hzS,hzU⟩).trans_lt hn

end IGBlueprint.Lib.N4_1
end


/-! Bank probes can be chosen at fixed physical points. The paired
harmonic profile is continuous on the common active domain, so the
two countable probe bounds extend to the full open intersection. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Complex
namespace IGBlueprint.Lib.N4_1

def ambientPhysicalBankGrid (D : ℕ → ℂ) (J : Set ℂ) (a b : ℝ)
    (G : ℂ → ℂ) (f : ℂ → ℝ) : Prop :=
  ∀ n : ℕ, ∃ m : ℕ, ∀ k : ℕ, D k∈J →
    G (D k)∈ambientBankStrip a b (1/((m:ℝ)+1)) → |f (D k)|≤1/((n:ℝ)+1)

theorem ambient_physical_bank_grid_measurable {Y : Type} [MeasurableSpace Y]
    (D : ℕ → ℂ) (J : Set ℂ) {a b : Y → ℝ} (ha : Measurable a) (hb : Measurable b)
    {G : Y → ℂ → ℂ} {f : Y → ℂ → ℝ}
    (hG : ∀ k, Measurable (fun y => G y (D k))) (hf : ∀ k, Measurable (fun y => f y (D k))) :
    MeasurableSet {y | ambientPhysicalBankGrid D J (a y) (b y) (G y) (f y)} := by
  have hm (m k : ℕ) : MeasurableSet
      {y | G y (D k)∈ambientBankStrip (a y) (b y) (1/((m:ℝ)+1))} := by
    unfold ambientBankStrip
    exact (measurableSet_lt (ha.sub_const _) (measurable_re.comp (hG k))).inter
      ((measurableSet_lt (measurable_re.comp (hG k)) (hb.add_const _)).inter
        ((measurableSet_lt measurable_const (measurable_im.comp (hG k))).inter
          (measurableSet_lt (measurable_im.comp (hG k)) measurable_const)))
  have hc (n m k : ℕ) : MeasurableSet {y | D k∈J →
      G y (D k)∈ambientBankStrip (a y) (b y) (1/((m:ℝ)+1)) → |f y (D k)|≤1/((n:ℝ)+1)} := by
    by_cases h : D k∈J
    · simp only [h,true_implies]
      have he : {y | G y (D k)∈ambientBankStrip (a y) (b y) (1/((m:ℝ)+1)) →
          |f y (D k)|≤1/((n:ℝ)+1)} =
        {y | G y (D k)∈ambientBankStrip (a y) (b y) (1/((m:ℝ)+1))}ᶜ ∪
          {y | |f y (D k)|≤1/((n:ℝ)+1)} := by ext y; simp only [mem_setOf_eq,mem_union,mem_compl_iff]; tauto
      rw [he]
      exact (hm m k).compl.union (measurableSet_le (continuous_abs.measurable.comp (hf k)) measurable_const)
    · simp [h]
  have he : {y | ambientPhysicalBankGrid D J (a y) (b y) (G y) (f y)} =
      ⋂ n : ℕ, ⋃ m : ℕ, ⋂ k : ℕ, {y | D k∈J →
        G y (D k)∈ambientBankStrip (a y) (b y) (1/((m:ℝ)+1)) → |f y (D k)|≤1/((n:ℝ)+1)} := by
    ext y
    simp [ambientPhysicalBankGrid]
  rw [he]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m => MeasurableSet.iInter (hc n m)

theorem ambient_physical_bank_grid_of_limits (D : ℕ → ℂ) {J : Set ℂ} {a b : ℝ}
    (hab : a≤b) {G : ℂ → ℂ} {f g : ℂ → ℝ}
    (hread : ∀ z∈J, G z∈H → f z= -g (G z))
    (hlim : ∀ x∈Icc a b, Tendsto g (𝓝[H] (x:ℂ)) (𝓝 0)) :
    ambientPhysicalBankGrid D J a b G f := by
  intro n
  obtain ⟨m,hm⟩ := ambient_bank_uniform_bound_of_limits hab hlim n
  refine ⟨m,fun k hk hG => ?_⟩
  rw [hread _ hk hG.2.2.1,abs_neg]
  exact hm _ hG

theorem ambient_physical_pair_grid_bound {D : ℕ → ℂ} (hD : DenseRange D)
    {U J₁ J₂ : Set ℂ} (hU : IsOpen U) (hJ₁ : U⊆J₁) (hJ₂ : U⊆J₂)
    {a₁ b₁ a₂ b₂ : ℝ} {G₁ G₂ : ℂ → ℂ} {f₁ f₂ δ : ℂ → ℝ}
    (hG₁ : ContinuousOn G₁ U) (hG₂ : ContinuousOn G₂ U)
    (hδ : ContinuousOn δ U) (he : ∀ z∈U, δ z=f₂ z-f₁ z)
    (hc₁ : ambientPhysicalBankGrid D J₁ a₁ b₁ G₁ f₁)
    (hc₂ : ambientPhysicalBankGrid D J₂ a₂ b₂ G₂ f₂) :
    ∀ n : ℕ, ∃ m₁ m₂ : ℕ, ∀ z∈U,
      G₁ z∈ambientBankStrip a₁ b₁ (1/((m₁:ℝ)+1)) →
      G₂ z∈ambientBankStrip a₂ b₂ (1/((m₂:ℝ)+1)) → |δ z|≤2/((n:ℝ)+1) := by
  intro n
  obtain ⟨m₁,hm₁⟩ := hc₁ n
  obtain ⟨m₂,hm₂⟩ := hc₂ n
  let S₁ := ambientBankStrip a₁ b₁ (1/((m₁:ℝ)+1))
  let S₂ := ambientBankStrip a₂ b₂ (1/((m₂:ℝ)+1))
  have hopen (a b ε : ℝ) : IsOpen (ambientBankStrip a b ε) :=
    (isOpen_lt continuous_const continuous_re).inter
      ((isOpen_lt continuous_re continuous_const).inter ((isOpen_lt continuous_const continuous_im).inter
        (isOpen_lt continuous_im continuous_const)))
  let O := U∩G₁ ⁻¹' S₁∩G₂ ⁻¹' S₂
  have hO : IsOpen O := (hG₂.mono inter_subset_left).isOpen_inter_preimage
    (hG₁.isOpen_inter_preimage hU (hopen _ _ _)) (hopen _ _ _)
  have hD' : O⊆closure (O∩range D) := hD.open_subset_closure_inter hO
  have hsmall : EqOn (fun z => max (|δ z|-2/((n:ℝ)+1)) 0) (fun _ => (0:ℝ)) (O∩range D) := by
    rintro _ ⟨hz,⟨k,rfl⟩⟩
    have h₁ := hm₁ k (hJ₁ hz.1.1) hz.1.2
    have h₂ := hm₂ k (hJ₂ hz.1.1) hz.2
    apply max_eq_right
    rw [he _ hz.1.1]
    exact sub_nonpos.2 ((abs_sub _ _).trans ((add_le_add h₂ h₁).trans_eq (by ring)))
  have hc : ContinuousOn (fun z => max (|δ z|-2/((n:ℝ)+1)) 0) O :=
    continuous_max.comp_continuousOn (((hδ.mono (inter_subset_left.trans inter_subset_left)).abs.sub continuousOn_const).prodMk continuousOn_const)
  refine ⟨m₁,m₂,fun z hz h₁ h₂ => ?_⟩
  have h := hsmall.of_subset_closure hc continuousOn_const inter_subset_left hD' ⟨⟨hz,h₁⟩,h₂⟩
  exact sub_nonpos.1 ((le_max_left _ _).trans_eq h)

end IGBlueprint.Lib.N4_1
end


set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Complex QuantumZipper InteractingSLE ConformalImage
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open InteractingSLE.ZhanGT4 (stepC tendsto_stepC)

def ambientRecordPassive {Y : Type} (R : Y → ℝ≥0∞ × (ℝ≥0 → ℝ)) (d : Y) (a : ℝ) : ℝ :=
  let T := (R d).1.toNNReal
  (R d).2 T+limUnder atTop (fun n : ℕ =>
    (ambientLiveForward (fun t (_ : Unit) => (R d).2 t) () ((a:ℂ)+stepC n*I) T).re)

theorem ambient_record_passive_measurable {Y : Type} [MeasurableSpace Y]
    {R : Y → ℝ≥0∞ × (ℝ≥0 → ℝ)} (hR : Measurable R) (hRc : ∀ d, Continuous (R d).2) (a : ℝ) :
    Measurable (fun d => ambientRecordPassive R d a) := by
  let W (t : ℝ≥0) (d : Y) := (R d).2 t
  let T (d : Y) := (R d).1.toNNReal
  have hm (t : ℝ≥0) : Measurable (W t) := (measurable_pi_apply t).comp hR.snd
  have hT : Measurable T := ENNReal.measurable_toNNReal.comp hR.fst
  have hWm : Measurable (fun d => W (T d) d) :=
    (measurable_uncurry_of_continuous_of_measurable hRc hm).comp (hT.prodMk measurable_id)
  have hF := ambient_live_forward_joint hm hRc
  refine hWm.add (StronglyMeasurable.limUnder (l:=atTop) (f:=fun n d =>
    (ambientLiveForward W d ((a:ℂ)+stepC n*I) (T d)).re) ?_).measurable
  intro n
  exact (Complex.measurable_re.comp (hF.comp ((NNReal.continuous_coe.measurable.comp hT).prodMk
    (measurable_const.prodMk measurable_id)))).stronglyMeasurable

theorem ambient_record_passive_read {Y : Type} {R : Y → ℝ≥0∞ × (ℝ≥0 → ℝ)} {d : Y}
    (hW : Continuous (R d).2) {a : ℝ} {u : ℝ → ℂ}
    (hu : IsForwardSol (Ito.rpath (R d).2) (a:ℂ) (R d).1.toNNReal u) :
    ambientRecordPassive R d a=(gmap (Ito.rpath (R d).2) (R d).1.toNNReal a).re := by
  let T := (R d).1.toNNReal
  let W := Ito.rpath (R d).2
  let z (n : ℕ) : ℂ := (a:ℂ)+stepC n*I
  have hWc : Continuous W := hW.comp continuous_real_toNNReal
  obtain ⟨δ,hδ,hlow⟩ := exists_two_mul_le_norm_of_isForwardSol T.coe_nonneg hu
  have hz : Tendsto z atTop (𝓝 (a:ℂ)) := by
    simpa only [z,zero_mul,add_zero] using (tendsto_stepC.mul_const I).const_add (a:ℂ)
  have hzH (n : ℕ) : z n∈H := by
    change 0<(z n).im
    simp only [z,add_im,ofReal_im,mul_im,stepC,ofReal_re,I_im,mul_one,I_re,mul_zero,zero_add,add_zero]
    positivity
  have hnear : ∀ᶠ n in atTop, z n∉fwdHull W T := by
    have hlim : Tendsto (fun n => ‖z n-(a:ℂ)‖*Real.exp (2/δ^2*(T:ℝ))) atTop (𝓝 0) := by
      simpa only [sub_self,norm_zero,zero_mul] using ((hz.sub_const (a:ℂ)).norm.mul_const (Real.exp (2/δ^2*(T:ℝ))))
    filter_upwards [hlim.eventually_lt_const hδ] with n hn
    exact not_mem_fwdHull_of_isForwardSol hWc hu hδ hlow (hzH n) hn
  have hEq : (fun n => (ambientLiveForward (fun t (_ : Unit) => (R d).2 t) () (z n) T).re)=ᶠ[atTop]
      (fun n => (fwdMap W T (z n)).re) := by
    filter_upwards [hnear] with n hn
    unfold ambientLiveForward
    rw [max_eq_left T.coe_nonneg,if_pos ⟨hzH n,hn⟩]
  have hlim : Tendsto (fun n => (fwdMap W T (z n)).re) atTop (𝓝 (u T).re) :=
    (continuous_re.tendsto _).comp ((tendsto_fwdMap_of_isForwardSol hWc T.coe_nonneg hu).comp
      (tendsto_nhdsWithin_iff.2 ⟨hz,Eventually.of_forall hzH⟩))
  unfold ambientRecordPassive
  change (R d).2 T+limUnder atTop (fun n => (ambientLiveForward (fun t (_ : Unit) => (R d).2 t) () (z n) T).re)=_
  rw [(hlim.congr' hEq.symm).limUnder_eq,gmap,fwdMap_eq_of_isForwardSol hWc hu ⟨T.coe_nonneg,le_rfl⟩,add_re,ofReal_re]
  change (R d).2 T+(u T).re=(u T).re+(R d).2 (T:ℝ).toNNReal
  rw [Real.toNNReal_coe,add_comm]

end IGBlueprint.Lib.N4_1
end


/-! All physical grid quantities are Borel reads of the two frozen
physical records. The active chart is read only at fixed physical
probe points, with zero on swallowed points. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory QuantumZipper InteractingSLE
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1

def ambientRecordLiveForward {Y : Type} (R : Y → ℝ≥0∞ × (ℝ≥0 → ℝ)) (d : Y) (z : ℂ) : ℂ :=
  ambientLiveForward (fun t (_ : Unit) => (R d).2 t) () z (R d).1.toNNReal

set_option maxHeartbeats 1000000 in
theorem ambient_record_live_forward_measurable {Y : Type} [MeasurableSpace Y]
    {R : Y → ℝ≥0∞ × (ℝ≥0 → ℝ)} (hR : Measurable R) (hRc : ∀ d, Continuous (R d).2) (z : ℂ) :
    Measurable (fun d => ambientRecordLiveForward R d z) := by
  let W (t : ℝ≥0) (d : Y) := (R d).2 t
  have hF := ambient_live_forward_joint (W:=W) (fun t => (measurable_pi_apply t).comp hR.snd) hRc
  exact hF.comp (((NNReal.continuous_coe.measurable.comp ENNReal.measurable_toNNReal).comp hR.fst).prodMk
    (measurable_const.prodMk measurable_id))

set_option maxHeartbeats 1000000 in
theorem ambient_record_physical_bank_grid_measurable {Y : Type} [MeasurableSpace Y]
    {q : ℝ} {w v : Word} {R₁ R₂ : Y → ℝ≥0∞ × (ℝ≥0 → ℝ)}
    (hR₁ : Measurable R₁) (hR₂ : Measurable R₂)
    (hc₁ : ∀ d, Continuous (R₁ d).2) (hc₂ : ∀ d, Continuous (R₂ d).2)
    {J : Set ℂ} (hJ : MeasurableSet J) {ψ : ℂ → ℂ} (hψ : Measurable ψ)
    {a₀ : ℂ → ℝ} (ha₀ : Measurable a₀) (f : ℂ → ℂ) (U : Set ℂ) (l r : ℝ) (D : ℕ → ℂ) :
    MeasurableSet {d | ambientPhysicalBankGrid D U
      (ambientRecordPassive R₁ d l-(R₁ d).2 (R₁ d).1.toNNReal)
      (ambientRecordPassive R₁ d r-(R₁ d).2 (R₁ d).1.toNNReal)
      (ambientRecordLiveForward R₁ d ∘ f)
      (fun z => ambientRecordPointTarget q w v R₁ R₂ J ψ a₀ (d,f z))} := by
  have hW : Measurable (fun d => (R₁ d).2 (R₁ d).1.toNNReal) :=
    (measurable_uncurry_of_continuous_of_measurable hc₁
      (fun t => (measurable_pi_apply t).comp hR₁.snd)).comp
      ((ENNReal.measurable_toNNReal.comp hR₁.fst).prodMk measurable_id)
  exact ambient_physical_bank_grid_measurable D U
    ((ambient_record_passive_measurable hR₁ hc₁ l).sub hW)
    ((ambient_record_passive_measurable hR₁ hc₁ r).sub hW)
    (fun k => ambient_record_live_forward_measurable hR₁ hc₁ (f (D k)))
    (fun k => (ambient_record_point_target_measurable hR₁ hR₂ hc₁ hc₂ hJ hψ ha₀).comp
      (measurable_id.prodMk measurable_const))

end IGBlueprint.Lib.N4_1
end


set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Complex QuantumZipper InteractingSLE IGBlueprint Classical
open scoped NNReal ENNReal
open ConformalImage
namespace IGBlueprint.Lib.N4_1

/-- The measured physical bank grid controls the actual centered
canonical profile at every active probe from a generated record. -/
theorem canonical_record_grid_bound {N : Nest} {A : Launch} (hA : A.valid N)
    {q : ℝ} {a : Stage} (hW : Continuous a.W) (hW0 : a.W 0=0)
    {Y : Type} [MeasurableSpace Y] {R₁ R₂ : Y → ℝ≥0∞ × (ℝ≥0 → ℝ)}
    {d : Y} (hread : R₁ d=(a.life,a.W)) {v : Word}
    {J : Set ℂ} {ψ : ℂ → ℂ} {α : ℂ → ℝ} (hJ : MapsTo (localCoord A.embed) (points N.outer.inside) J)
    {L R : ℝ} {e : ℕ → ℂ}
    {uL uR : ℝ → ℂ}
    (hl : IsForwardSol (Ito.rpath a.W) (A.wall L:ℂ) a.life.toNNReal uL)
    (hr : IsForwardSol (Ito.rpath a.W) (A.wall R:ℂ) a.life.toNNReal uR)
    (hgrid : ambientPhysicalBankGrid e (points N.outer.inside)
      (ambientRecordPassive R₁ d (A.wall L)-(R₁ d).2 (R₁ d).1.toNNReal)
      (ambientRecordPassive R₁ d (A.wall R)-(R₁ d).2 (R₁ d).1.toNNReal)
      (ambientRecordLiveForward R₁ d ∘ localCoord A.embed)
      (fun z => ambientRecordPointTarget q A.word v R₁ R₂ J ψ α (d,localCoord A.embed z))) :
    let b := recordForceStage A.word a
    let T := a.life.toNNReal
    let W := fun t : ℝ => a.W t.toNNReal
    ∀ ε>0, ∃ η>0, ∀ k : ℕ, e k∈points N.outer.inside →
      localCoord A.embed (e k)∈H\fwdHull W T →
      fwdMap W T (localCoord A.embed (e k))∈{z | (gmap W T (A.wall L)).re-W T-η<z.re ∧
        z.re<(gmap W T (A.wall R)).re-W T+η ∧ 0<z.im ∧ z.im<η} →
      |canonicalCenteredDiscrepancy q A b T (ambientReferenceActiveMean q v R₂ d) ψ α
        (fwdMap W T (localCoord A.embed (e k)))|≤ε := by
  intro b T W ε hε
  have hWc : Continuous (R₁ d).2 := by rw [hread]; exact hW
  have hleft : ambientRecordPassive R₁ d (A.wall L)=(gmap W T (A.wall L)).re := by
    have he := ambient_record_passive_read hWc (by rw [hread]; exact hl)
    have hEq : (gmap (Ito.rpath (R₁ d).2) (R₁ d).1.toNNReal (A.wall L)).re=(gmap W T (A.wall L)).re := by
      rw [hread]
      rfl
    exact he.trans hEq
  have hright : ambientRecordPassive R₁ d (A.wall R)=(gmap W T (A.wall R)).re := by
    have he := ambient_record_passive_read hWc (by rw [hread]; exact hr)
    have hEq : (gmap (Ito.rpath (R₁ d).2) (R₁ d).1.toNNReal (A.wall R)).re=(gmap W T (A.wall R)).re := by
      rw [hread]
      rfl
    exact he.trans hEq
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨m,hm⟩ := hgrid n
  refine ⟨1/((m:ℝ)+1),by positivity,fun k hk hact hstrip => ?_⟩
  have hF : ambientRecordLiveForward R₁ d (localCoord A.embed (e k))=fwdMap W T (localCoord A.embed (e k)) := by
    unfold ambientRecordLiveForward ambientLiveForward
    rw [hread,max_eq_left T.coe_nonneg]
    change (if localCoord A.embed (e k)∈H\fwdHull W T then fwdMap W T (localCoord A.embed (e k)) else 0)=_
    rw [if_pos hact]
  have hWT : (R₁ d).2 (R₁ d).1.toNNReal=W T := by
    rw [hread]
    change a.W T=a.W (T:ℝ).toNNReal
    rw [Real.toNNReal_coe]
  have hs : (ambientRecordLiveForward R₁ d ∘ localCoord A.embed) (e k)∈
      ambientBankStrip (ambientRecordPassive R₁ d (A.wall L)-(R₁ d).2 (R₁ d).1.toNNReal)
        (ambientRecordPassive R₁ d (A.wall R)-(R₁ d).2 (R₁ d).1.toNNReal) (1/((m:ℝ)+1)) := by
    rw [Function.comp_apply,hF,hleft,hright,hWT]
    exact hstrip
  have h := hm k hk hs
  have hDis := canonical_record_discrepancy_direct (q:=q) hA hW (v:=v) (R₂:=R₂) d hread (ψ:=ψ) (α:=α) hJ (e k) hk
  have hRead := canonical_centered_read (a:=b) (q:=q) (s:=T) (R:=ambientReferenceActiveMean q v R₂ d)
    (ψ:=ψ) (α:=α) hW hW0 hact
  change canonicalLaunchDiscrepancy q A b T (ambientReferenceActiveMean q v R₂ d) ψ α (e k)=
    -ambientRecordPointTarget q A.word v R₁ R₂ J ψ α (d,localCoord A.embed (e k)) at hDis
  rw [hRead] at hDis
  change canonicalCenteredDiscrepancy q A b T (ambientReferenceActiveMean q v R₂ d) ψ α
    (fwdMap W T (localCoord A.embed (e k))) =
      -ambientRecordPointTarget q A.word v R₁ R₂ J ψ α (d,localCoord A.embed (e k)) at hDis
  rw [hDis,abs_neg]
  exact h.trans hn.le

end IGBlueprint.Lib.N4_1
#print axioms IGBlueprint.Lib.N4_1.canonical_record_grid_bound
