import IGBlueprint.Lib.N77_5FinFstRerAcc

/-!
# Node 77.5, `RerouteStep`: the exchange near a common head and near a common tail

`head_step`: `X` and `Y` have the same head. A simple curve follows `X` a little longer and then `Y`.
`tail_step`: `X` and `Y` have the same tail. A simple curve follows `X` almost up to the tail and then `Y`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.Lib.N77_5FinFst

open IGBlueprint IGBlueprint.Lib

/-- What the exchange gives: `C` follows `X` to `X a` and `Y` from `Y b` on, and runs in `V` in between. -/
structure Glued (X Y C : Curve) (a b θ θ' : ℝ) (V : Set Sph) : Prop where
  simple : C.Simple
  pos : 0 < θ
  lt : θ < θ'
  lt1 : θ' < 1
  head : C.part 0 θ = X.part 0 a
  tail : C.part θ' 1 = Y.part b 1
  mid : C.run '' Icc θ θ' ⊆ V

/-- Right of a time the curve stays in an open set. -/
theorem stay_right (X : Curve) {O : Set Sph} (hO : IsOpen O) {u w : ℝ} (huw : u < w) (h : X.run u ∈ O) :
    ∃ s ∈ Ioo u w, X.run '' Icc u s ⊆ O := by
  obtain ⟨δ,hδ,h1⟩ := Metric.isOpen_iff.1 (hO.preimage (run_cont X)) u h
  refine ⟨min ((u+w)/2) (u+δ/2),⟨lt_min (by linarith) (by linarith),(min_le_left _ _).trans_lt (by linarith)⟩,?_⟩
  rintro _ ⟨t,ht,rfl⟩
  refine h1 (Metric.mem_ball.2 ?_)
  rw [Real.dist_eq,abs_of_nonneg (by linarith [ht.1])]
  linarith [ht.2.trans (min_le_right _ _)]

theorem stay_left (X : Curve) {O : Set Sph} (hO : IsOpen O) {u w : ℝ} (hwu : w < u) (h : X.run u ∈ O) :
    ∃ s ∈ Ioo w u, X.run '' Icc s u ⊆ O := by
  obtain ⟨δ,hδ,h1⟩ := Metric.isOpen_iff.1 (hO.preimage (run_cont X)) u h
  refine ⟨max ((u+w)/2) (u-δ/2),⟨(by linarith : w < (u+w)/2).trans_le (le_max_left _ _),max_lt (by linarith) (by linarith)⟩,?_⟩
  rintro _ ⟨t,ht,rfl⟩
  refine h1 (Metric.mem_ball.2 ?_)
  rw [Real.dist_eq,abs_of_nonpos (by linarith [ht.2])]
  linarith [(le_max_right _ _).trans ht.1]

theorem closed_image (X : Curve) (a b : ℝ) : IsClosed (X.run '' Icc a b) := (isCompact_Icc.image (run_cont X)).isClosed

theorem run_ne {X : Curve} (hX : X.Simple) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) : X.run s ≠ X.run t := fun e =>
  hst.ne (hX ⟨hs,hst.le.trans ht⟩ ⟨hs.trans hst.le,ht⟩ e)

variable {X Y : Curve}

/-- **The exchange behind a common head.** -/
theorem head_step (hX : X.Simple) (hY : Y.Simple) (tX : X.trace ⊆ closure half) (tY : Y.trace ⊆ closure half) {u u' w w' : ℝ}
    (hu : 0 ≤ u) (hu' : 0 ≤ u') (huw : u < w) (huw' : u' < w') (hw : w ≤ 1) (hw' : w' ≤ 1) (he : X.run u = Y.run u')
    (hS : X.run '' Icc 0 u = Y.run '' Icc 0 u') (hA : Acc (X.run '' Icc 0 u) (X.run u)) {O : Set Sph} (hO : IsOpen O) (hq : X.run u ∈ O) :
    ∃ a ∈ Ioo u w, ∃ b ∈ Ioo u' w', X.run '' Icc u a ⊆ O ∧ Y.run '' Icc u' b ⊆ O ∧ ∃ C θ θ', Glued X Y C a b θ θ' (O ∩ closure half) := by
  obtain ⟨t₁,ht₁,hO₁⟩ := stay_right Y hO huw' (he ▸ hq)
  obtain ⟨s₁,hs₁,hO₂⟩ := stay_right X hO huw hq
  have ht11 : t₁ < 1 := ht₁.2.trans_le hw'
  have q1 : X.run u ∉ Y.run '' Icc t₁ 1 := by
    rintro ⟨t,ht,e⟩
    exact run_ne hY hu' (ht₁.1.trans_le ht.1) ht.2 (he.symm.trans e.symm)
  obtain ⟨O',hO',hqO',key⟩ := hA (O ∩ (Y.run '' Icc t₁ 1)ᶜ) (hO.inter (closed_image Y _ _).isOpen_compl) ⟨hq,q1⟩
  obtain ⟨t₀,ht₀,hO₃⟩ := stay_right Y hO' ht₁.1 (he ▸ hqO')
  have q0 : X.run u ∉ Y.run '' Icc t₀ 1 := by
    rintro ⟨t,ht,e⟩
    exact run_ne hY hu' (ht₀.1.trans_le ht.1) ht.2 (he.symm.trans e.symm)
  obtain ⟨s₀,hs₀,hO₄⟩ := stay_right X (hO'.inter (closed_image Y t₀ 1).isOpen_compl) hs₁.1 ⟨hqO',q0⟩
  have hs01 : s₀ ≤ 1 := (hs₀.2.trans hs₁.2).le.trans hw
  have ht01 : t₀ ≤ 1 := (ht₀.2.trans ht11).le
  have hs00 : 0 ≤ s₀ := hu.trans hs₀.1.le
  have ht00 : 0 ≤ t₀ := hu'.trans ht₀.1.le
  have Xoff {s : ℝ} (h : u < s) (h1 : s ≤ 1) : X.run s ∉ X.run '' Icc 0 u := by
    rintro ⟨r,hr,e⟩
    exact run_ne hX hr.1 (hr.2.trans_lt h) h1 e
  have Yoff {s : ℝ} (h : u' < s) (h1 : s ≤ 1) : Y.run s ∉ X.run '' Icc 0 u := by
    rw [hS]; rintro ⟨r,hr,e⟩
    exact run_ne hY hr.1 (hr.2.trans_lt h) h1 e
  have hdis : Disjoint (X.run '' Icc 0 s₀) (Y.run '' Icc t₀ 1) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨s,hs,rfl⟩ ⟨t,ht,e⟩
    rcases le_or_gt s u with h | h
    · exact Yoff (ht₀.1.trans_le ht.1) ht.2 (e ▸ ⟨s,⟨hs.1,h⟩,rfl⟩)
    · exact (hO₄ ⟨s,⟨h.le,hs.2⟩,rfl⟩).2 ⟨t,ht,e⟩
  have hxy : X.run s₀ ≠ Y.run t₀ := fun e => disjoint_left.1 hdis ⟨s₀,⟨hs00,le_rfl⟩,rfl⟩ ⟨t₀,⟨le_rfl,ht01⟩,e.symm⟩
  obtain ⟨P,p1,p2,p3,p4⟩ := key _ ⟨⟨(hO₄ ⟨s₀,⟨hs₀.1.le,le_rfl⟩,rfl⟩).1,tX ⟨s₀,⟨hs00,hs01⟩,rfl⟩⟩,Xoff hs₀.1 hs01⟩ _
    ⟨⟨hO₃ ⟨t₀,⟨ht₀.1.le,le_rfl⟩,rfl⟩,tY ⟨t₀,⟨ht00,ht01⟩,rfl⟩⟩,Yoff ht₀.1 ht01⟩ hxy
  obtain ⟨a,ha,b,hb,ha',hb',C,c1,θ,θ',c2,c3,c4,c5,c6,c7⟩ := splice hX hY p1 ⟨hs00,hs01⟩ ⟨ht00,ht01⟩ p2 p3 hdis
    (fun h => (p4 h).2 ⟨0,⟨le_rfl,hu⟩,rfl⟩) (fun h => (p4 h).1.1.2 ⟨1,⟨ht11.le,le_rfl⟩,rfl⟩)
  have hau : u < a := not_le.1 fun h => (p4 ha').2 ⟨a,⟨ha.1.le,h⟩,rfl⟩
  have hbt : b < t₁ := not_le.1 fun h => (p4 hb').1.1.2 ⟨b,⟨h,hb.2.le⟩,rfl⟩
  exact ⟨a,⟨hau,(ha.2.trans_lt hs₀.2).trans hs₁.2⟩,b,⟨ht₀.1.trans_le hb.1,hbt.trans ht₁.2⟩,
    (image_mono (Icc_subset_Icc le_rfl (ha.2.trans hs₀.2.le))).trans hO₂,(image_mono (Icc_subset_Icc le_rfl hbt.le)).trans hO₁,
    C,θ,θ',⟨c1,c2,c3,c4,c5,c6,c7.trans fun p hp => ⟨(p4 hp).1.1.1,(p4 hp).1.2⟩⟩⟩

/-- **The exchange in front of a common tail.** -/
theorem tail_step (hX : X.Simple) (hY : Y.Simple) (tX : X.trace ⊆ closure half) (tY : Y.trace ⊆ closure half) {v v' w w' : ℝ}
    (hv : v ≤ 1) (hv' : v' ≤ 1) (hwv : w < v) (hwv' : w' < v') (hw : 0 ≤ w) (hw' : 0 ≤ w') (he : X.run v = Y.run v')
    (hS : X.run '' Icc v 1 = Y.run '' Icc v' 1) (hA : Acc (Y.run '' Icc v' 1) (Y.run v')) {O : Set Sph} (hO : IsOpen O) (hq : Y.run v' ∈ O) :
    ∃ a ∈ Ioo w v, ∃ b ∈ Ioo w' v', X.run '' Icc a v ⊆ O ∧ Y.run '' Icc b v' ⊆ O ∧ ∃ C θ θ', Glued X Y C a b θ θ' (O ∩ closure half) := by
  obtain ⟨s₁,hs₁,hO₁⟩ := stay_left X hO hwv (he ▸ hq)
  obtain ⟨t₁,ht₁,hO₂⟩ := stay_left Y hO hwv' hq
  have hs10 : 0 < s₁ := hw.trans_lt hs₁.1
  have q1 : Y.run v' ∉ X.run '' Icc 0 s₁ := by
    rintro ⟨t,ht,e⟩
    exact run_ne hX ht.1 (ht.2.trans_lt hs₁.2) hv (e.trans he.symm)
  obtain ⟨O',hO',hqO',key⟩ := hA (O ∩ (X.run '' Icc 0 s₁)ᶜ) (hO.inter (closed_image X _ _).isOpen_compl) ⟨hq,q1⟩
  obtain ⟨s₀,hs₀,hO₃⟩ := stay_left X hO' hs₁.2 (he ▸ hqO')
  have q0 : Y.run v' ∉ X.run '' Icc 0 s₀ := by
    rintro ⟨t,ht,e⟩
    exact run_ne hX ht.1 (ht.2.trans_lt hs₀.2) hv (e.trans he.symm)
  obtain ⟨t₀,ht₀,hO₄⟩ := stay_left Y (hO'.inter (closed_image X 0 s₀).isOpen_compl) ht₁.2 ⟨hqO',q0⟩
  have hs00 : 0 ≤ s₀ := hs10.le.trans hs₀.1.le
  have hs01 : s₀ ≤ 1 := hs₀.2.le.trans hv
  have ht00 : 0 ≤ t₀ := (hw'.trans ht₁.1.le).trans ht₀.1.le
  have ht01 : t₀ ≤ 1 := ht₀.2.le.trans hv'
  have Yoff {s : ℝ} (h : s < v') (h1 : 0 ≤ s) : Y.run s ∉ Y.run '' Icc v' 1 := by
    rintro ⟨r,hr,e⟩
    exact run_ne hY h1 (h.trans_le hr.1) hr.2 e.symm
  have Xoff {s : ℝ} (h : s < v) (h1 : 0 ≤ s) : X.run s ∉ Y.run '' Icc v' 1 := by
    rw [←hS]; rintro ⟨r,hr,e⟩
    exact run_ne hX h1 (h.trans_le hr.1) hr.2 e.symm
  have hdis : Disjoint (X.run '' Icc 0 s₀) (Y.run '' Icc t₀ 1) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨s,hs,rfl⟩ ⟨t,ht,e⟩
    rcases le_or_gt v' t with h | h
    · exact Xoff (hs.2.trans_lt hs₀.2) hs.1 (e ▸ ⟨t,⟨h,ht.2⟩,rfl⟩)
    · exact (hO₄ ⟨t,⟨ht.1,h.le⟩,rfl⟩).2 ⟨s,hs,e.symm⟩
  have hxy : X.run s₀ ≠ Y.run t₀ := fun e => disjoint_left.1 hdis ⟨s₀,⟨hs00,le_rfl⟩,rfl⟩ ⟨t₀,⟨le_rfl,ht01⟩,e.symm⟩
  obtain ⟨P,p1,p2,p3,p4⟩ := key _ ⟨⟨hO₃ ⟨s₀,⟨le_rfl,hs₀.2.le⟩,rfl⟩,tX ⟨s₀,⟨hs00,hs01⟩,rfl⟩⟩,Xoff hs₀.2 hs00⟩ _
    ⟨⟨(hO₄ ⟨t₀,⟨le_rfl,ht₀.2.le⟩,rfl⟩).1,tY ⟨t₀,⟨ht00,ht01⟩,rfl⟩⟩,Yoff ht₀.2 ht00⟩ hxy
  obtain ⟨a,ha,b,hb,ha',hb',C,c1,θ,θ',c2,c3,c4,c5,c6,c7⟩ := splice hX hY p1 ⟨hs00,hs01⟩ ⟨ht00,ht01⟩ p2 p3 hdis
    (fun h => (p4 h).1.1.2 ⟨0,⟨le_rfl,hs10.le⟩,rfl⟩) (fun h => (p4 h).2 ⟨1,⟨hv',le_rfl⟩,rfl⟩)
  have hbv : b < v' := not_le.1 fun h => (p4 hb').2 ⟨b,⟨h,hb.2.le⟩,rfl⟩
  have has : s₁ < a := not_le.1 fun h => (p4 ha').1.1.2 ⟨a,⟨ha.1.le,h⟩,rfl⟩
  exact ⟨a,⟨hs₁.1.trans has,ha.2.trans_lt hs₀.2⟩,b,⟨(ht₁.1.trans ht₀.1).trans_le hb.1,hbv⟩,
    (image_mono (Icc_subset_Icc has.le le_rfl)).trans hO₁,(image_mono (Icc_subset_Icc (ht₀.1.le.trans hb.1) le_rfl)).trans hO₂,
    C,θ,θ',⟨c1,c2,c3,c4,c5,c6,c7.trans fun p hp => ⟨(p4 hp).1.1.1,(p4 hp).1.2⟩⟩⟩

end IGBlueprint.Lib.N77_5FinFst
