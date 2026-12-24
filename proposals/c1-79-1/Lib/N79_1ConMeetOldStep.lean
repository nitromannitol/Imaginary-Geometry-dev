import IGBlueprint.Lib.N79_1ConMeetOldCore
import IGBlueprint.Lib.N27_1CapChart
import IGBlueprint.Lib.N21_2PullRestrict
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N5_2WeightRead
import IGBlueprint.Lib.N8_4RawRoot
import IGBlueprint.Lib.N14_1LocalField

/-! ## `MeetOn` on the old edge: two usual lines which meet are launched together -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Root79Line2

open IGBlueprint.Lib.N62_4 IGBlueprint.Lib.N62_4ChartLaw

open IGBlueprint AnnularCut IGBlueprint.Lib IGBlueprint.Root79Transport IGBlueprint.Lib.N79_1
  IGBlueprint.Root79Tail IGBlueprint.Lib.N62_4
open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open QuantumZipper InteractingSLE InteractingSLE.R16
open QuantumZipper.CA (schwarzReflect)
open scoped NNReal ENNReal Real Classical

lemma steps_right (b : Steps) (hb : b.valid) (t0 : ℝ) :
    ∃ a, ∀ᶠ t in 𝓝[>] t0, b.value t = a ∧ t ∉ b.changes := by
  have h1 : ∀ᶠ t in 𝓝[>] t0, t ∉ b.changes := by
    have : ((b.changes.erase t0 : Finset ℝ) : Set ℝ)ᶜ ∈ 𝓝 t0 :=
      (b.changes.erase t0).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
    filter_upwards [nhdsWithin_le_nhds this, self_mem_nhdsWithin] with t ht htt h
    exact ht (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨(mem_Ioi.1 htt).ne', h⟩))
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h1
  obtain ⟨m, hm⟩ := exists_between (mem_Ioi.1 hu)
  refine ⟨b.value m, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (mem_Ioi.1 hu)] with t ht
  refine ⟨?_, hsub ht⟩
  refine isPreconnected_Ioo.induction₂ (fun x y => b.value x = b.value y) (fun x hx => ?_)
    (fun x y z _ _ _ h h' => h.trans h') (fun x y _ _ h => h.symm) ht hm
  have := hb x (fun h => hsub hx h)
  exact nhdsWithin_le_nhds (this.mono fun z hz => hz.symm)

lemma steps_left (b : Steps) (hb : b.valid) (t0 : ℝ) :
    ∃ a, ∀ᶠ t in 𝓝[<] t0, b.value t = a ∧ t ∉ b.changes := by
  have h1 : ∀ᶠ t in 𝓝[<] t0, t ∉ b.changes := by
    have : ((b.changes.erase t0 : Finset ℝ) : Set ℝ)ᶜ ∈ 𝓝 t0 :=
      (b.changes.erase t0).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
    filter_upwards [nhdsWithin_le_nhds this, self_mem_nhdsWithin] with t ht htt h
    exact ht (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨(mem_Iio.1 htt).ne, h⟩))
  obtain ⟨u, hu, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 h1
  obtain ⟨m, hm⟩ := exists_between (mem_Iio.1 hu)
  refine ⟨b.value m, ?_⟩
  filter_upwards [Ioo_mem_nhdsLT (mem_Iio.1 hu)] with t ht
  refine ⟨?_, hsub ht⟩
  refine isPreconnected_Ioo.induction₂ (fun x y => b.value x = b.value y) (fun x hx => ?_)
    (fun x y z _ _ _ h h' => h.trans h') (fun x y _ _ h => h.symm) ht hm
  have := hb x (fun h => hsub hx h)
  exact nhdsWithin_le_nhds (this.mono fun z hz => hz.symm)

/-- The cumulative weight of an ordered word does not change on an interval without marks. -/
lemma cum_const (w : Word) (hw : w.ordered) (s : Side) {y z : ℝ} (hy : y ∈ s.ray) (hz : z ∈ s.ray)
    (hm : ∀ m ∈ uIcc y z, m ∉ w.marks) : w.cum s |y| = w.cum s |z| := by
  have key : ∀ m : ℝ, m ∈ w.marks → (m < y ∧ m < z) ∨ (y < m ∧ z < m) := by
    intro m hmm
    have h := fun h => hm m h hmm
    rw [mem_uIcc] at h
    replace h := not_or.1 h
    rcases lt_trichotomy m y with h1 | h1 | h1
    · refine Or.inl ⟨h1, lt_of_not_ge fun h2 => h.2 ⟨h2, h1.le⟩⟩
    · rcases le_total y z with h2 | h2
      · exact absurd ⟨h1 ▸ le_rfl, h1 ▸ h2⟩ h.1
      · exact absurd ⟨h1 ▸ h2, h1 ▸ le_rfl⟩ h.2
    · refine Or.inr ⟨h1, lt_of_not_ge fun h2 => h.1 ⟨h1.le, h2⟩⟩
  cases s with
  | right =>
    have hy0 : 0 < y := by simpa [Side.ray, Side.sign] using hy
    have hz0 : 0 < z := by simpa [Side.ray, Side.sign] using hz
    change ∑ i : Fin w.right.length, (if |w.xR i| ≤ |y| then w.ρR i else 0) =
      ∑ i : Fin w.right.length, (if |w.xR i| ≤ |z| then w.ρR i else 0)
    refine Finset.sum_congr rfl fun i _ => ?_
    have h0 : 0 ≤ w.xR i := hw.2.2.2 i
    have hmk : w.xR i ∈ w.marks := mem_insert_of_mem _ (Or.inr ⟨i, rfl⟩)
    rw [abs_of_nonneg h0, abs_of_pos hy0, abs_of_pos hz0]
    refine if_congr ?_ rfl rfl
    rcases key _ hmk with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact iff_of_true h1.le h2.le
    · exact iff_of_false (not_le.2 h1) (not_le.2 h2)
  | left =>
    have hy0 : y < 0 := by simpa [Side.ray, Side.sign] using hy
    have hz0 : z < 0 := by simpa [Side.ray, Side.sign] using hz
    change ∑ i : Fin w.left.length, (if |w.xL i| ≤ |y| then w.ρL i else 0) =
      ∑ i : Fin w.left.length, (if |w.xL i| ≤ |z| then w.ρL i else 0)
    refine Finset.sum_congr rfl fun i _ => ?_
    have h0 : w.xL i ≤ 0 := hw.2.1 i
    have hmk : w.xL i ∈ w.marks := mem_insert_of_mem _ (Or.inl ⟨i, rfl⟩)
    simp only [abs_of_nonpos h0, abs_of_neg hy0, abs_of_neg hz0, neg_le_neg_iff]
    refine if_congr ?_ rfl rfl
    rcases key _ hmk with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact iff_of_false (not_le.2 h1) (not_le.2 h2)
    · exact iff_of_true h1.le h2.le

lemma marks_closed (w : Word) : IsClosed w.marks :=
  (((finite_range w.xL).union (finite_range w.xR)).insert 0).isClosed

/-- Every point of a usual path lies on its trace. -/
lemma usual_mem_trace {k : ℝ} {w : Word} {C : Set (Word × (Curve × HField))} {a : Stage} {g : HField}
    (hu : Usual k w C a g) (t : ℝ≥0) : pt (a.η t) ∈ a.path.trace := by
  have hg := hu.gen
  have htop := hu.top
  have hηi : Function.Injective a.η := by
    intro u v h
    exact hu.stage.1 (by simp [htop]) (by simp [htop]) h
  have hftc := N4_3Start.fromTime_continuousOn hg
  have hft : ∀ u : ℝ, u < 1 → a.fromTime u = pt (a.η (u / (1-u)).toNNReal) := fun u hu => by
    simp [Stage.fromTime, hu]
  have hf1 : a.fromTime 1 = pole := N4_5I.fromTime_one htop
  have hdiv : ∀ u v : ℝ, 0 ≤ u → u < v → v < 1 → u / (1-u) < v / (1-v) := by
    intro u v hu huv hv
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hdiv0 : ∀ u : ℝ, u ∈ Ico (0 : ℝ) 1 → 0 ≤ u / (1-u) := fun u hu =>
    div_nonneg hu.1 (by linarith [hu.2])
  have hfi : InjOn a.fromTime unitInterval := by
    intro x hx z hz h
    rcases lt_or_eq_of_le hx.2 with hx1 | hx1 <;> rcases lt_or_eq_of_le hz.2 with hz1 | hz1
    · rw [hft x hx1, hft z hz1] at h
      have h2 := hηi (OnePoint.coe_injective h)
      have h3 := congrArg (fun w : ℝ≥0 => (w : ℝ)) h2
      simp only [Real.coe_toNNReal _ (hdiv0 x ⟨hx.1, hx1⟩), Real.coe_toNNReal _ (hdiv0 z ⟨hz.1, hz1⟩)] at h3
      rcases lt_trichotomy x z with hh | hh | hh
      · exact absurd h3 (hdiv x z hx.1 hh hz1).ne
      · exact hh
      · exact absurd h3 (hdiv z x hz.1 hh hx1).ne'
    · rw [hft x hx1, hz1, hf1] at h; exact absurd h (OnePoint.coe_ne_infty _)
    · rw [hft z hz1, hx1, hf1] at h; exact absurd h.symm (OnePoint.coe_ne_infty _)
    · rw [hx1, hz1]
  set u : ℝ := (t : ℝ) / (1 + t) with hudef
  have ht0 : (0 : ℝ) ≤ t := t.2
  have hu1 : u < 1 := by rw [hudef, div_lt_one (by linarith)]; linarith
  have hu0 : 0 ≤ u := div_nonneg ht0 (by linarith)
  have hut : (u / (1-u)).toNNReal = t := by
    have h1 : (0 : ℝ) < 1 + t := by linarith
    have : u / (1-u) = t := by
      rw [hudef]; field_simp; ring
    rw [this, Real.toNNReal_coe]
  obtain ⟨ψ, hψ, hr⟩ := N29_7Fin.run_ofFun hftc hfi
  have hsur : u ∈ ψ '' Icc 0 1 := by
    have h2 := intermediate_value_Icc zero_le_one hψ.cont
    rw [hψ.zero, hψ.one] at h2
    exact h2 ⟨hu0, hu1.le⟩
  obtain ⟨v, hv, hve⟩ := hsur
  refine ⟨v, hv, ?_⟩
  change (Curve.ofFun a.fromTime).run v = _
  rw [hr v hv, hve, hft u hu1, hut]

/-- The region of a grown cut lies in that of the cut. -/
lemma window_le_of_reads {I J : AnnularCut} (hI : I.marked) (hJ : J.marked) {Φ : ℂ → ℂ}
    (hv : ∀ w ∈ J.openStrip, Φ w ∈ I.openStrip ∧ I.logPoint (Φ w) = J.logPoint w) : J.window ≤ I.window := by
  have hr : J.region ⊆ I.region := by
    intro x hx
    have hbJ := hJ.2.2.2.2.1.1.2.2.1
    have hbI := hI.2.2.2.2.1.1.2.2.1
    obtain ⟨_, ⟨u, hu, rfl⟩, rfl⟩ := hbJ.surjOn hx
    have hu0 : u ≠ 0 := by
      intro h
      have := hu.1
      rw [h, norm_zero] at this
      exact absurd this (not_lt.2 (Real.exp_pos _).le)
    have hnu : 0 < ‖u‖ := norm_pos_iff.2 hu0
    set w : ℂ := (J.modulus : ℂ) + Complex.log u with hw
    have hwS : w ∈ J.openStrip := by
      have h1 := (Real.lt_log_iff_exp_lt hnu).2 hu.1
      have h2 := Real.log_neg hnu hu.2
      show w.re ∈ Ioo 0 J.modulus
      rw [hw, add_re, ofReal_re, log_re]
      exact ⟨by linarith, by linarith⟩
    have hJw : J.logPoint w = J.map (pt u) := by
      unfold AnnularCut.logPoint
      rw [hw, add_sub_cancel_left, Complex.exp_log hu0]
    obtain ⟨hΦ, he⟩ := hv w hwS
    rw [← hJw, ← he]
    refine hbI.mapsTo ⟨_, ?_, rfl⟩
    have h1 : (Φ w).re ∈ Ioo 0 I.modulus := hΦ
    show Complex.exp (Φ w - (I.modulus : ℂ)) ∈ ring I.modulus
    refine ⟨?_, ?_⟩
    · rw [Complex.norm_exp, sub_re, ofReal_re, Real.exp_lt_exp]; linarith [h1.1]
    · rw [Complex.norm_exp, sub_re, ofReal_re, Real.exp_lt_one_iff]; linarith [h1.2]
  exact interior_mono (preimage_mono hr)

set_option maxHeartbeats 1000000 in
/-- A contact on the old edge of two lines which are usual on both sides goes on, when it lies on the same side of
the two roots.  `E` is the edge line of the grown cut `J`, `I.edgeLine ..` that of the cut `I`, along which `A` runs
around the time `κ s` of the contact. -/
theorem old_core (p : PairParameters) (hp : p.good) (I J : AnnularCut) (hI : I.marked) (hJ : J.marked)
    (ho : J.outer = I.outer) {Φ Φc : ℂ → ℂ}
    (hv : ∀ w ∈ J.openStrip, Φ w ∈ I.openStrip ∧ I.logPoint (Φ w) = J.logPoint w)
    (hlim : Tendsto Φ (𝓝[J.openStrip] (J.modulus : ℂ)) (𝓝 (I.modulus : ℂ))) (hCl : Closes I J Φ Φc)
    (h : Fld I.window) {c ε y c' ε' y' : ℝ} (hε : 0 < ε) (hε2 : 2*ε < min π J.modulus)
    (hε' : 0 < ε') (hε2' : 2*ε' < min π I.modulus) (hyc : |y-c| < ε) (hyc' : |y'-c'| < ε')
    (hw₁ : (eWord p J true c ε y).ready) (hw₂ : (eWord p I true c' ε' y').ready)
    {C : Set (Word × (Curve × HField))}
    {G : ∀ i : DiskRadii, Word × Fld (diskRadiiNest i).middle.inside → Curve}
    {S : ∀ i : DiskRadii, (ℕ → ℝ) × Curve → Curve}
    {E : ∀ i : DiskRadii, (ℕ → ℝ) × HField → Fld (diskRadiiNest i).middle.inside}
    (hReady : ∀ p ∈ C, p.1.ready)
    (hTest : ∀ q ∈ C, ∀ᵐ X ∂gauss, ∀ i, (q.1,X) ∈ diskCodeValid ChartCodeGood primCode i →
      G i (openingWord q.1, E i (X,q.2.2)) = S i (X,q.2.1))
    (hCode : ∀ i X (L : Launch), L.valid (diskRadiiNest i) →
      EqOn (primCode X) (localCoord L.embed) (points (diskRadiiNest i).middle.inside) →
      EqOn (fun z => (logCode X z).im) L.arg (points (diskRadiiNest i).middle.inside) →
      (∀ z ∈ closure (onSphere (diskRadiiNest i).outer.inside), value z ∈ Hbar ∧
        Tendsto (fun u => pt (primCode X u)) (𝓝[QuantumZipper.H] (value z)) (𝓝 (L.embed z))) →
      (∀ c, c.start = pt 0 → c.trace ⊆ closure half → S i (X,c) = L.segment (diskRadiiNest i) c) ∧
        ∀ h, E i (X,h) = L.localField (diskRadiiNest i) p.q h)
    {a : Stage} {g : HField} (sa : EdgeSample p J true c ε y C (restrictField J.window h) a g)
    (hma : ∀ z ∈ (eWord p J true c ε y).marks, z ≠ 0 → realPt z ∉ a.path.trace)
    {b : Stage} {g' : HField} (sb : EdgeSample p I true c' ε' y' C h b g')
    (hmb : ∀ z ∈ (eWord p I true c' ε' y').marks, z ≠ 0 → realPt z ∉ b.path.trace)
    {A H : Curve} (hA : A.Simple) (hH : H.Simple) (htr : H.trace ⊆ J.strip ∪ J.base)
    {κ : ℝ → ℝ} (hκc : ContinuousOn κ (Icc 0 1)) (hκm : StrictMonoOn κ (Icc 0 1))
    (hκI : MapsTo κ (Icc 0 1) (Icc 0 1)) (hκ1 : κ 1 = 1)
    (hκ : ∀ v ∈ Icc (0 : ℝ) 1, A.run (κ v) = pt (Φc (value (H.run v))))
    {s0 s q0 q : ℝ} (hs0 : 0 ≤ s0) (hs0s : s0 < s) (hs1 : s < 1) (hq0 : 0 ≤ q0) (hq0q : q0 < q) (hq1 : q < 1)
    (himg : H.run '' Icc s0 s = (J.edgeLine p true c ε y (restrictField J.window h)).run '' Icc q0 q)
    (h0 : H.run s0 = (J.edgeLine p true c ε y (restrictField J.window h)).run q0)
    (h1 : H.run s = (J.edgeLine p true c ε y (restrictField J.window h)).run q)
    (hbase : H.run s ∈ J.base)
    (hold : ∀ᶠ t : ℝ in 𝓝 (value (H.run s)).im, (Φc ((t:ℂ)*Complex.I)).re = 0)
    (hHt : ∀ᶠ t in 𝓝 (value (H.run s)).im, leftHeight p J t = leftHeight p I (Φc ((t:ℂ)*Complex.I)).im)
    {a_ b_ : ℝ} (ha_ : 0 ≤ a_) (hat : a_ < κ s) (htb : κ s < b_) (hb_ : b_ < 1)
    (hsub : (A.part a_ b_).subarc (I.edgeLine p true c' ε' y' h))
    (hside : 0 < (y - (value (H.run s)).im) * (y' - (Φc (value (H.run s))).im)) :
    ∃ u ∈ Ioc s 1, ∃ v ∈ Ioc q 1,
      H.run '' Icc s u = (J.edgeLine p true c ε y (restrictField J.window h)).run '' Icc q v := by
  set EJ := J.edgeLine p true c ε y (restrictField J.window h) with hEJ
  set B := I.edgeLine p true c' ε' y' h with hB
  have hk : (0 : ℝ) < p.q := hp.1.1
  obtain ⟨σ, hσc, hσm, hσ0, hErun, hEin, hima⟩ := edge_rep sa hyc
  obtain ⟨σ', hσc', hσm', hσ0', hBrun, hBin, himb⟩ := edge_rep sb hyc'
  change ∀ u ∈ unitInterval, EJ.run u = pt (-Complex.I * (a.η (σ u).toNNReal - y)) at hErun
  change ∀ u ∈ unitInterval, B.run u = pt (-Complex.I * (b.η (σ' u).toNNReal - y')) at hBrun
  have hηa : Function.Injective a.η := fun u v e =>
    sa.usual.stage.1 (by simp [sa.usual.top]) (by simp [sa.usual.top]) e
  have hηb : Function.Injective b.η := fun u v e =>
    sb.usual.stage.1 (by simp [sb.usual.top]) (by simp [sb.usual.top]) e
  have hηac : Continuous a.η := N4_3Start.eta_continuous sa.usual.gen
  have hηbc : Continuous b.η := N4_3Start.eta_continuous sb.usual.gen
  have hσnn : ∀ u ∈ unitInterval, 0 ≤ σ u := fun u hu => by
    have := hσm.monotoneOn ⟨le_rfl, zero_le_one⟩ hu hu.1
    rwa [hσ0] at this
  have hσnn' : ∀ u ∈ unitInterval, 0 ≤ σ' u := fun u hu => by
    have := hσm'.monotoneOn ⟨le_rfl, zero_le_one⟩ hu hu.1
    rwa [hσ0'] at this
  have hptI : ∀ z w : ℂ, pt (-Complex.I * z) = pt (-Complex.I * w) → z = w := fun z w e =>
    mul_left_cancel₀ (neg_ne_zero.2 I_ne_zero) (OnePoint.coe_injective e)
  have hqI : q ∈ unitInterval := ⟨hq0.trans hq0q.le, hq1.le⟩
  have hsI : s ∈ unitInterval := ⟨hs0.trans hs0s.le, hs1.le⟩
  set P : ℝ≥0 := (σ q).toNNReal with hP
  set w0 : ℝ := (a.η P).re - y with hw0
  have hHs : H.run s = pt (-Complex.I * (a.η P - y)) := by rw [h1, hErun q hqI]
  have haP : (a.η P).im = 0 := by
    obtain ⟨z, hz, e⟩ := hbase
    rw [hHs] at e
    have := congrArg re (OnePoint.coe_injective e)
    rw [show z.re = 0 from hz] at this
    simpa using this.symm
  have haPw : a.η P - (y : ℂ) = (w0 : ℂ) := Complex.ext (by simp [hw0]) (by simp [haP])
  have hvs : value (H.run s) = -Complex.I * (w0 : ℂ) := by rw [hHs, haPw]; rfl
  have hyx : (value (H.run s)).im = -w0 := by rw [hvs]; simp
  rw [hyx] at hold hHt hside
  obtain ⟨r, hr, φ, hφ, θ0, hθ0, hθ0R, hrel⟩ :=
    IGBlueprint.ChartTurn.old_edge I J hI hJ ho hv hlim hCl hold
  rw [neg_neg] at hφ hθ0 hθ0R hrel
  set M := schwarzReflect φ with hM
  have hw0b : (w0 : ℂ) ∈ ball (w0 : ℂ) r := mem_ball_self hr
  have hMd : DifferentiableOn ℂ M (ball (w0 : ℂ) r) := hφ.differentiableOn_schwarzReflect
  have hMi : InjOn M (ball (w0 : ℂ) r) := hφ.injOn_schwarzReflect
  have hMim := fun (z : ℂ) (hz : z ∈ ball (w0 : ℂ) r) => hφ.im_schwarzReflect hz
  have hMc : ∀ z ∈ ball (w0 : ℂ) r, ContinuousAt M z := fun z hz =>
    (hMd.differentiableAt (isOpen_ball.mem_nhds hz)).continuousAt
  -- the closed map near the contact
  have hm0 : 0 < J.modulus := hJ.2.2.2.1
  have hext : ∀ ζ ∈ ball (w0 : ℂ) r, 0 ≤ ζ.im → ζ.im < J.modulus → Φc (-Complex.I*ζ) = -Complex.I * M ζ := by
    intro ζ hζ h0ζ hm
    rcases h0ζ.lt_or_eq with hpos | hz
    · obtain ⟨hS, he, -, -⟩ := hrel ζ ⟨hpos, hζ⟩
      rw [hCl.eq hS, he]
    have hS : -Complex.I*ζ ∈ closedStrip J.modulus := by
      show (-Complex.I*ζ).re ∈ Icc 0 J.modulus
      have : (-Complex.I*ζ).re = ζ.im := by simp
      rw [this]; exact ⟨h0ζ, hm.le⟩
    set f : ℝ → ℂ := fun t => ζ + t*Complex.I with hf
    have hfc : Continuous f := continuous_const.add (continuous_ofReal.mul continuous_const)
    have hf0 : f 0 = ζ := by simp [hf]
    have hfl : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 ζ) :=
      hf0 ▸ (hfc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ∈ QuantumZipper.H ∩ ball (w0 : ℂ) r := by
      filter_upwards [hfl.eventually (isOpen_ball.mem_nhds hζ), self_mem_nhdsWithin] with t ht htp
      refine ⟨?_, ht⟩
      show 0 < (f t).im
      have htp' : (0 : ℝ) < t := htp
      simp [hf, ← hz, htp']
    have h2 : Tendsto (fun t => Φc (-Complex.I * f t)) (𝓝[>] (0 : ℝ)) (𝓝 (Φc (-Complex.I*ζ))) := by
      refine (hCl.cont _ hS).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hfl.const_mul _, ?_⟩)
      filter_upwards [hev] with t ht
      have h3 := (hrel _ ht).1.1
      have h4 := (hrel _ ht).1.2
      exact ⟨le_of_lt h3, le_of_lt h4⟩
    have h5 : Tendsto (fun t => Φc (-Complex.I * f t)) (𝓝[>] (0 : ℝ)) (𝓝 (-Complex.I * M ζ)) := by
      refine (((hMc ζ hζ).tendsto.comp hfl).const_mul (-Complex.I)).congr' ?_
      filter_upwards [hev] with t ht
      obtain ⟨hS', he, -, -⟩ := hrel _ ht
      simp only [Function.comp_apply]
      rw [hCl.eq hS', he]
    exact tendsto_nhds_unique h2 h5
  have hMw0 : (M (w0 : ℂ)).im = 0 := (hMim _ hw0b).2.1 (by simp)
  set T : ℂ → ℂ := fun z => M (z - y) + y' with hT
  set x : ℂ := a.η P with hx
  have hxw : x - (y : ℂ) = (w0 : ℂ) := haPw
  have hTx : T x = M (w0 : ℂ) + y' := by rw [hT]; simp only [hxw]
  have hTxim : (T x).im = 0 := by rw [hTx]; simp [hMw0]
  have hxre : x.re = y + w0 := by rw [hw0]; ring
  have hΦvs : Φc (value (H.run s)) = -Complex.I * M (w0 : ℂ) := by
    rw [hvs]; exact hext _ hw0b (by simp) (by simpa using hm0)
  have hsign : 0 < x.re * (T x).re := by
    rw [hΦvs] at hside
    have e1 : (-Complex.I * M (w0 : ℂ)).im = -(M (w0 : ℂ)).re := by simp
    rw [e1] at hside
    have e2 : (T x).re = y' - -(M (w0 : ℂ)).re := by rw [hTx, add_re, ofReal_re]; ring
    have e3 : x.re = y - -w0 := by rw [hxre]; ring
    rw [e2, e3]; exact hside
  have hx0 : x.re ≠ 0 := left_ne_zero_of_mul hsign.ne'
  have hTx0 : (T x).re ≠ 0 := right_ne_zero_of_mul hsign.ne'
  -- the time of the contact on the two other curves
  set t : ℝ := κ s with ht
  obtain ⟨ρp, ρq, hρp, -, hρq, -, gg, -, hgb, hgc, hgm, hgI, hgR, -⟩ :=
    IGBlueprint.Lib.N79_1Nest.piece_change hA (R := B) (by
      intro u hu v hv e
      rw [hBrun u hu, hBrun v hv] at e
      have e2 := congrArg (fun w : ℝ≥0 => (w : ℝ)) (hηb (sub_left_injective (hptI _ _ e)))
      simp only [Real.coe_toNNReal _ (hσnn' u hu), Real.coe_toNNReal _ (hσnn' v hv)] at e2
      exact hσm'.injOn hu hv e2) ha_ (hat.trans htb) hb_.le hsub
  have htI : t ∈ Icc a_ b_ := ⟨hat.le, htb.le⟩
  have hgI01 : ∀ z ∈ Icc a_ b_, gg z ∈ unitInterval := fun z hz =>
    ⟨hρp.trans (hgI hz).1, (hgI hz).2.trans hρq⟩
  set ρ := gg t with hρ
  have hρI : ρ ∈ unitInterval := hgI01 t htI
  have hρ1 : ρ < 1 := by
    have : ρ < gg b_ := hgm htI ⟨(hat.trans htb).le, le_rfl⟩ htb
    rw [hgb] at this
    exact this.trans_le hρq
  have hbρ : b.η (σ' ρ).toNNReal = T x := by
    have e : B.run ρ = pt (-Complex.I * M (w0 : ℂ)) := by
      rw [hρ, hgR t htI, ht, hκ s hsI, hΦvs]
    rw [hBrun ρ hρI] at e
    have e2 := hptI _ _ e
    rw [hTx]
    linear_combination e2
  set Q : ℝ≥0 := (σ' ρ).toNNReal with hQ
  -- `H` and the edge line of `J` move together before the contact
  have hHi : InjOn H.run (Icc (0 : ℝ) 1) := hH
  have hHc : ContinuousOn H.run (Icc (0 : ℝ) 1) := N1_2.continuousOn_run H
  have hEc : ContinuousOn EJ.run (Icc (0 : ℝ) 1) := N1_2.continuousOn_run EJ
  have hEi : InjOn EJ.run (Icc (0 : ℝ) 1) := by
    intro u hu v hv e
    rw [hErun u hu, hErun v hv] at e
    have e2 := congrArg (fun w : ℝ≥0 => (w : ℝ)) (hηa (sub_left_injective (hptI _ _ e)))
    simp only [Real.coe_toNNReal _ (hσnn u hu), Real.coe_toNNReal _ (hσnn v hv)] at e2
    exact hσm.injOn hu hv e2
  have hss : Icc s0 s ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hs0 hs1.le
  have hqq : Icc q0 q ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hq0 hq1.le
  obtain ⟨mm, -, hmmono, hmmaps, hmme, -⟩ := arc_corr (f := H.run) (g := EJ.run) hs0s.le hq0q.le
    (hHc.mono hss) (hHi.mono hss) (hEc.mono hqq) (hEi.mono hqq)
    (fun u hu => by rw [himg]; exact mem_image_of_mem _ hu) h0.symm
  have hqq0 : q ∈ Icc q0 q := ⟨hq0q.le, le_rfl⟩
  have hmmq : mm q = s := hHi (hss (hmmaps hqq0)) hsI (by rw [hmme q hqq0, h1])
  -- the marks, the two half discs and the heights near the contact
  set w₁ := eWord p J true c ε y with hw₁d
  set w₂ := eWord p I true c' ε' y' with hw₂d
  have hTc : ContinuousAt T x := by
    refine ContinuousAt.add ?_ continuousAt_const
    refine ContinuousAt.comp (g := M) ?_ (continuousAt_id.sub continuousAt_const)
    show ContinuousAt M (x - y)
    rw [hxw]; exact hMc _ hw0b
  have hsubc : Tendsto (fun z : ℂ => z - y) (𝓝 x) (𝓝 (w0 : ℂ)) :=
    hxw ▸ (continuous_id.sub continuous_const).tendsto x
  have hmark₁ : x.re ∉ w₁.marks := by
    intro hm
    refine hma _ hm hx0 ?_
    have : realPt x.re = pt x := by
      show pt ((x.re : ℝ) : ℂ) = pt x
      exact congrArg pt (Complex.ext (by simp) (by simp [haP]))
    rw [this]; exact usual_mem_trace sa.usual P
  have hmark₂ : (T x).re ∉ w₂.marks := by
    intro hm
    refine hmb _ hm hTx0 ?_
    have : realPt (T x).re = pt (b.η Q) := by
      show pt (((T x).re : ℝ) : ℂ) = pt (b.η Q)
      rw [hbρ]
      exact congrArg pt (Complex.ext (by simp) (by simp [hTxim]))
    rw [this]; exact usual_mem_trace sb.usual Q
  have hev : ∀ᶠ z in 𝓝 x, z - (y : ℂ) ∈ ball (w0 : ℂ) r ∧ ‖z - y + c‖ < ε ∧ ‖M (z - y) + c'‖ < ε' ∧
      z.re ∉ w₁.marks ∧ (T z).re ∉ w₂.marks ∧ 0 < x.re * z.re ∧ 0 < (T x).re * (T z).re ∧
      leftHeight p J (-(z.re - y)) = leftHeight p I (Φc ((-(z.re - y) : ℝ) * Complex.I)).im := by
    refine (hsubc.eventually (isOpen_ball.mem_nhds hw0b)).and ?_
    have hc1 : ∀ᶠ z : ℂ in 𝓝 x, ‖z - (y:ℂ) + (c:ℂ)‖ < ε := by
      refine ((hsubc.add_const (c : ℂ)).norm).eventually (gt_mem_nhds ?_)
      have := hEin q ⟨hqI.1, hq1⟩
      rwa [← hP, hxw] at this
    have hc2 : ∀ᶠ z in 𝓝 x, ‖M (z - y) + c'‖ < ε' := by
      refine ((((hMc _ hw0b).tendsto.comp hsubc).add_const (c' : ℂ)).norm).eventually (gt_mem_nhds ?_)
      have := hBin ρ ⟨hρI.1, hρ1⟩
      rw [← hQ, hbρ, hTx] at this
      simpa using this
    have hc3 : ∀ᶠ z in 𝓝 x, z.re ∉ w₁.marks :=
      continuous_re.continuousAt.eventually ((marks_closed w₁).isOpen_compl.mem_nhds hmark₁)
    have hTr : ContinuousAt (fun z => (T z).re) x := continuous_re.continuousAt.comp hTc
    have hc4 : ∀ᶠ z in 𝓝 x, (T z).re ∉ w₂.marks :=
      hTr.eventually ((marks_closed w₂).isOpen_compl.mem_nhds hmark₂)
    have hc5 : ∀ᶠ z in 𝓝 x, 0 < x.re * z.re :=
      (continuous_const.mul continuous_re).continuousAt.eventually
        (lt_mem_nhds (mul_self_pos.2 hx0))
    have hc6 : ∀ᶠ z in 𝓝 x, 0 < (T x).re * (T z).re :=
      (continuousAt_const.mul hTr).eventually (lt_mem_nhds (mul_self_pos.2 hTx0))
    have hc7 : ∀ᶠ z in 𝓝 x, leftHeight p J (-(z.re - y)) =
        leftHeight p I (Φc ((-(z.re - y) : ℝ) * Complex.I)).im := by
      have hcc : Tendsto (fun z : ℂ => -(z.re - y)) (𝓝 x) (𝓝 (-w0)) := by
        have : -(x.re - y) = -w0 := by rw [hw0]
        exact this ▸ ((continuous_re.sub continuous_const).neg).tendsto x
      exact hcc.eventually hHt
    filter_upwards [hc1, hc2, hc3, hc4, hc5, hc6, hc7] with z e1 e2 e3 e4 e5 e6 e7
    exact ⟨e1, e2, e3, e4, e5, e6, e7⟩
  obtain ⟨r1, hr1, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  -- times near the contact
  have hcq : ContinuousWithinAt (fun u => a.η (σ u).toNNReal) unitInterval q :=
    hηac.continuousAt.comp_continuousWithinAt
      (continuous_real_toNNReal.continuousAt.comp_continuousWithinAt (hσc q hqI))
  have hevq : ∀ᶠ u in 𝓝[unitInterval] q, a.η (σ u).toNNReal ∈ ball x r1 := by
    refine hcq.tendsto.eventually (isOpen_ball.mem_nhds ?_)
    exact mem_ball_self hr1
  obtain ⟨δ, hδ, hδ'⟩ := Metric.mem_nhdsWithin_iff.1 hevq
  have hκs : ContinuousOn (fun u => κ (mm u)) (Icc q0 q) := by
    have : ContinuousOn mm (Icc q0 q) := by
      obtain ⟨m2, hm2c, -, hm2maps, hm2e, -⟩ := arc_corr (f := H.run) (g := EJ.run) hs0s.le hq0q.le
        (hHc.mono hss) (hHi.mono hss) (hEc.mono hqq) (hEi.mono hqq)
        (fun u hu => by rw [himg]; exact mem_image_of_mem _ hu) h0.symm
      exact hm2c.congr fun u hu => hHi (hss (hmmaps hu)) (hss (hm2maps hu)) (by rw [hmme u hu, hm2e u hu])
    exact hκc.comp this fun u hu => hss (hmmaps hu)
  have hevκ : ∀ᶠ u in 𝓝[Icc q0 q] q, a_ < κ (mm u) := by
    refine (hκs q hqq0).tendsto.eventually (lt_mem_nhds ?_)
    rw [hmmq]; exact hat
  obtain ⟨δ2, hδ2, hδ2'⟩ := Metric.mem_nhdsWithin_iff.1 hevκ
  obtain ⟨u0, hu0l, hu0q⟩ := exists_between (show max q0 (max (q - δ) (q - δ2)) < q from
    max_lt hq0q (max_lt (by linarith) (by linarith)))
  have hu0q0 : q0 ≤ u0 := (le_max_left _ _).trans hu0l.le
  have hu0I : u0 ∈ unitInterval := ⟨hq0.trans hu0q0, hu0q.le.trans hq1.le⟩
  have hsub0 : Icc u0 q ⊆ Icc q0 q := Icc_subset_Icc_left hu0q0
  have hsubI : Icc u0 q ⊆ unitInterval := hsub0.trans hqq
  have hnear : ∀ u ∈ Icc u0 q, a.η (σ u).toNNReal ∈ ball x r1 ∧ a_ < κ (mm u) := by
    intro u hu
    have h1' : q - δ < u := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) (hu0l.trans_le hu.1)
    have h2' : q - δ2 < u := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) (hu0l.trans_le hu.1)
    constructor
    · refine hδ' ⟨?_, hsubI hu⟩
      rw [mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith [hu.2]⟩
    · refine hδ2' ⟨?_, hsub0 hu⟩
      rw [mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith [hu.2]⟩
  have hκm' : ∀ u ∈ Icc u0 q, κ (mm u) ∈ Icc a_ t := by
    intro u hu
    refine ⟨(hnear u hu).2.le, ?_⟩
    have h2 : mm u ≤ mm q := hmmono.monotoneOn (hsub0 hu) hqq0 hu.2
    rw [hmmq] at h2
    exact hκm.monotoneOn (hss (hmmaps (hsub0 hu))) hsI h2
  have hκab : ∀ u ∈ Icc u0 q, κ (mm u) ∈ Icc a_ b_ := fun u hu => ⟨(hκm' u hu).1, (hκm' u hu).2.trans htb.le⟩
  have hbu : ∀ u ∈ Icc u0 q, b.η (σ' (gg (κ (mm u)))).toNNReal = T (a.η (σ u).toNNReal) := by
    intro u hu
    set ζ : ℂ := a.η (σ u).toNNReal - y with hζ
    have hmem := hball _ (hnear u hu).1
    have hζb : ζ ∈ ball (w0 : ℂ) r := hmem.1
    have hζim : 0 ≤ ζ.im := by rw [hζ, sub_im, ofReal_im, sub_zero]; exact hima _
    have hζm : ζ.im < J.modulus := by
      have h3 := (hEin u ⟨(hsubI hu).1, lt_of_le_of_lt hu.2 hq1⟩)
      have h4 : ζ.im ≤ ‖ζ + c‖ := by
        have := Complex.abs_im_le_norm (ζ + c)
        simp only [add_im, ofReal_im, add_zero] at this
        exact (le_abs_self _).trans this
      have h5 := hε2.trans_le (min_le_right _ _)
      linarith
    have e : B.run (gg (κ (mm u))) = pt (-Complex.I * M ζ) := by
      rw [hgR _ (hκab u hu), hκ _ (hss (hmmaps (hsub0 hu))), hmme u (hsub0 hu), hErun u (hsubI hu)]
      show pt (Φc (-Complex.I * ζ)) = _
      rw [hext ζ hζb hζim hζm]
    rw [hBrun _ (hgI01 _ (hκab u hu))] at e
    have e2 := hptI _ _ e
    show _ = M ζ + y'
    linear_combination e2
  -- the launch
  set P0 : ℝ≥0 := (σ u0).toNNReal with hP0
  set Q0 : ℝ≥0 := (σ' (gg (κ (mm u0)))).toNNReal with hQ0
  have hu0mem : u0 ∈ Icc u0 q := ⟨le_rfl, hu0q.le⟩
  have hqmem : q ∈ Icc u0 q := ⟨hu0q.le, le_rfl⟩
  have hP0P : P0 < P := (Real.toNNReal_lt_toNNReal_iff_of_nonneg (hσnn _ hu0I)).2 (hσm hu0I hqI hu0q)
  have hrange : ∀ τ ∈ Icc P0 P, ∃ u ∈ Icc u0 q, (σ u).toNNReal = τ := by
    intro τ hτ
    have h2 := intermediate_value_Icc hu0q.le (hσc.mono hsubI)
    have h3 : (τ : ℝ) ∈ Icc (σ u0) (σ q) := by
      constructor
      · have := NNReal.coe_le_coe.2 hτ.1
        rwa [hP0, Real.coe_toNNReal _ (hσnn _ hu0I)] at this
      · have := NNReal.coe_le_coe.2 hτ.2
        rwa [hP, Real.coe_toNNReal _ (hσnn _ hqI)] at this
    obtain ⟨u, hu, e⟩ := h2 h3
    exact ⟨u, hu, by rw [e, Real.toNNReal_coe]⟩
  have hτball : ∀ τ ∈ Icc P0 P, a.η τ ∈ ball x r1 := by
    intro τ hτ
    obtain ⟨u, hu, rfl⟩ := hrange τ hτ
    exact (hnear u hu).1
  have hTd : DifferentiableOn ℂ T (ball x r1) := by
    refine DifferentiableOn.add_const (y' : ℂ) ?_
    refine hMd.comp (differentiableOn_id.sub_const (y : ℂ)) fun z hz => (hball z hz).1
  have hTi : InjOn T (ball x r1) := by
    intro z hz z' hz' e
    have h2 := hMi (hball z hz).1 (hball z' hz').1 (add_right_cancel e)
    exact sub_left_injective h2
  have hQ0Q : ∀ u ∈ Icc u0 q, (σ' (gg (κ (mm u)))).toNNReal ∈ Icc Q0 Q := by
    intro u hu
    have k1 : κ (mm u0) ≤ κ (mm u) := hκm.monotoneOn (hss (hmmaps (hsub0 hu0mem))) (hss (hmmaps (hsub0 hu)))
      (hmmono.monotoneOn (hsub0 hu0mem) (hsub0 hu) hu.1)
    have g1 := hgm.monotoneOn (hκab u0 hu0mem) (hκab u hu) k1
    have g2 := hgm.monotoneOn (hκab u hu) htI (hκm' u hu).2
    constructor
    · exact Real.toNNReal_le_toNNReal (hσm'.monotoneOn (hgI01 _ (hκab u0 hu0mem)) (hgI01 _ (hκab u hu)) g1)
    · exact Real.toNNReal_le_toNNReal (hσm'.monotoneOn (hgI01 _ (hκab u hu)) hρI g2)
  have hQ0Q' : Q0 ≤ Q := (hQ0Q u0 hu0mem).2
  have hbn : Continuous (fun τ : ℝ => b.η τ.toNNReal) := hηbc.comp continuous_real_toNNReal
  have han : Continuous (fun τ : ℝ => a.η τ.toNNReal) := hηac.comp continuous_real_toNNReal
  have hbni : ∀ (l u : ℝ), 0 ≤ l → InjOn (fun τ : ℝ => b.η τ.toNNReal) (Icc l u) := by
    intro l u hl z hz z' hz' e
    have h2 := congrArg (fun w : ℝ≥0 => (w : ℝ)) (hηb e)
    simpa only [Real.coe_toNNReal _ (hl.trans hz.1), Real.coe_toNNReal _ (hl.trans hz'.1)] using h2
  have hTaη : ∀ (l u : ℝ), 0 ≤ l → (∀ τ ∈ Icc l u, a.η τ.toNNReal ∈ ball x r1) →
      ContinuousOn (fun τ : ℝ => T (a.η τ.toNNReal)) (Icc l u) ∧
        InjOn (fun τ : ℝ => T (a.η τ.toNNReal)) (Icc l u) := by
    intro l u hl hm
    refine ⟨hTd.continuousOn.comp han.continuousOn hm, ?_⟩
    intro z hz z' hz' e
    have h2 := congrArg (fun w : ℝ≥0 => (w : ℝ)) (hηa (hTi (hm z hz) (hm z' hz') e))
    simpa only [Real.coe_toNNReal _ (hl.trans hz.1), Real.coe_toNNReal _ (hl.trans hz'.1)] using h2
  have hPQ : (P0 : ℝ) ≤ P := NNReal.coe_le_coe.2 hP0P.le
  have hIccP : ∀ τ ∈ Icc (P0 : ℝ) P, τ.toNNReal ∈ Icc P0 P := fun τ hτ =>
    ⟨by have := Real.toNNReal_le_toNNReal hτ.1; rwa [Real.toNNReal_coe] at this,
      by have := Real.toNNReal_le_toNNReal hτ.2; rwa [Real.toNNReal_coe] at this⟩
  have hhT := hTaη (P0 : ℝ) P P0.2 fun τ hτ => hτball _ (hIccP τ hτ)
  have hTP0 : T (a.η (P0 : ℝ).toNNReal) = b.η (Q0 : ℝ).toNNReal := by
    rw [Real.toNNReal_coe, Real.toNNReal_coe, hQ0, hbu u0 hu0mem]
  obtain ⟨m1, hm1c, hm1m, hm1maps, hm1e, hm1a⟩ := arc_corr (f := fun τ : ℝ => b.η τ.toNNReal)
    (g := fun τ : ℝ => T (a.η τ.toNNReal)) (NNReal.coe_le_coe.2 hQ0Q') hPQ hbn.continuousOn
    (hbni _ _ Q0.2) hhT.1 hhT.2 (fun τ hτ => by
      obtain ⟨u, hu, e⟩ := hrange _ (hIccP τ hτ)
      refine ⟨((σ' (gg (κ (mm u)))).toNNReal : ℝ),
        ⟨NNReal.coe_le_coe.2 (hQ0Q u hu).1, NNReal.coe_le_coe.2 (hQ0Q u hu).2⟩, ?_⟩
      simp only [Real.toNNReal_coe]
      rw [hbu u hu, e]) hTP0
  have hTP : T (a.η P) = b.η Q := by rw [hbρ]
  have hPmem : (P : ℝ) ∈ Icc (P0 : ℝ) P := ⟨hPQ, le_rfl⟩
  have hm1e' : ∀ τ ∈ Icc (P0 : ℝ) (P : ℝ), b.η (m1 τ).toNNReal = T (a.η τ.toNNReal) := hm1e
  have hm1nn : ∀ τ ∈ Icc (P0 : ℝ) P, 0 ≤ m1 τ := fun τ hτ => Q0.2.trans (hm1maps hτ).1
  have hm1P : m1 P = Q := by
    refine hbni _ _ Q0.2 (hm1maps hPmem) ⟨NNReal.coe_le_coe.2 hQ0Q', le_rfl⟩ ?_
    beta_reduce
    rw [hm1e' _ hPmem]
    simp only [Real.toNNReal_coe]
    exact hTP
  set ff : ℝ≥0 → ℝ≥0 := fun τ => (m1 τ).toNNReal with hff
  have hmemR : ∀ τ ∈ Icc P0 P, (τ : ℝ) ∈ Icc (P0 : ℝ) P := fun τ hτ =>
    ⟨NNReal.coe_le_coe.2 hτ.1, NNReal.coe_le_coe.2 hτ.2⟩
  have hfm : StrictMonoOn ff (Icc P0 P) := fun τ hτ τ' hτ' h =>
    (Real.toNNReal_lt_toNNReal_iff_of_nonneg (hm1nn _ (hmemR τ hτ))).2
      (hm1m (hmemR τ hτ) (hmemR τ' hτ') (NNReal.coe_lt_coe.2 h))
  have hfP0 : ff P0 = Q0 := by rw [hff]; simp only [hm1a, Real.toNNReal_coe]
  have hfP : ff P = Q := by rw [hff]; simp only [hm1P, Real.toNNReal_coe]
  have hP0m : P0 ∈ Icc P0 P := ⟨le_rfl, hP0P.le⟩
  have hPm : P ∈ Icc P0 P := ⟨hP0P.le, le_rfl⟩
  have hfmaps : MapsTo ff (Icc P0 P) (Icc (ff P0) Q) := fun τ hτ =>
    ⟨hfm.monotoneOn hP0m hτ hτ.1, hfP ▸ hfm.monotoneOn hτ hPm hτ.2⟩
  have hfc : ContinuousOn ff (Icc P0 P) :=
    continuous_real_toNNReal.comp_continuousOn (hm1c.comp NNReal.continuous_coe.continuousOn hmemR)
  have hfs : SurjOn ff (Icc P0 P) (Icc (ff P0) Q) := by
    have := intermediate_value_Icc hP0P.le hfc
    rwa [hfP] at this
  have hfT : ∀ τ ∈ Icc P0 P, T (a.η τ) = b.η (ff τ) := by
    intro τ hτ
    have := hm1e' _ (hmemR τ hτ)
    simp only [Real.toNNReal_coe] at this
    exact this.symm
  set K1 : Set ℂ := a.η '' Icc 0 P0 with hK1
  set K2 : Set ℂ := b.η '' Icc 0 Q0 with hK2
  set O : Set ℂ := (ball x r1 ∩ T ⁻¹' K2ᶜ) ∩ K1ᶜ with hOdef
  have hO : IsOpen O :=
    (hTd.continuousOn.isOpen_inter_preimage isOpen_ball
      (isCompact_Icc.image hηbc).isClosed.isOpen_compl).inter (isCompact_Icc.image hηac).isClosed.isOpen_compl
  have hOb : O ⊆ ball x r1 := fun z hz => hz.1.1
  have hOa : ∀ τ ∈ Icc 0 P0, a.η τ ∉ O := fun τ hτ h => h.2 (mem_image_of_mem _ hτ)
  have hOb' : ∀ τ ∈ Icc 0 (ff P0), b.η τ ∉ T '' O := by
    rintro τ hτ ⟨z, hz, e⟩
    refine hz.1.2 ?_
    rw [e, hfP0] at *
    exact mem_image_of_mem _ hτ
  have hOret : ∀ τ ∈ Ioc P0 P, a.η τ ∈ O := by
    intro τ hτ
    have hτ' : τ ∈ Icc P0 P := ⟨hτ.1.le, hτ.2⟩
    refine ⟨⟨hτball τ hτ', ?_⟩, ?_⟩
    · rintro ⟨τ2, hτ2, e⟩
      rw [hfT τ hτ'] at e
      have := hηb e
      have h2 : ff P0 < ff τ := hfm hP0m hτ' hτ.1
      rw [hfP0] at h2
      exact absurd (hτ2.2) (not_le.2 (this ▸ h2))
    · rintro ⟨τ2, hτ2, e⟩
      exact absurd (hηa e ▸ hτ2.2) (not_le.2 hτ.1)
  set θ : ℂ → ℝ := fun z => θ0 (z - y) with hθd
  have hOsub : MapsTo (fun z : ℂ => z - y) O (ball (w0 : ℂ) r) := fun z hz => (hball z (hOb hz)).1
  have hθ : Lift O T θ := by
    refine ⟨hθ0.1.comp (continuousOn_id.sub continuousOn_const) hOsub, fun z hz => ?_⟩
    have : deriv T z = deriv M (z - y) := by
      rw [hT, deriv_add_const, deriv_comp_sub_const]
    rw [this]
    exact hθ0.2 _ (hOsub hz)
  have hθR : ∀ v : ℝ, (v : ℂ) ∈ O → θ v = 0 := by
    intro v hv'
    have h2 := hOsub hv'
    beta_reduce at h2
    rw [← ofReal_sub] at h2
    show θ0 ((v : ℂ) - y) = 0
    rw [← ofReal_sub]
    exact hθ0R _ h2
  have hTim : ∀ z, (T z).im = (M (z - y)).im := fun z => by simp [hT]
  have hTH : MapsTo T (O ∩ QuantumZipper.H) QuantumZipper.H := by
    rintro z ⟨hz, hzp⟩
    show 0 < (T z).im
    rw [hTim]
    exact (hMim _ (hOsub hz)).1 (by simpa using (show 0 < z.im from hzp))
  have hTR : ∀ z ∈ O, (T z).im = 0 ↔ z.im = 0 := by
    intro z hz
    have h2 := hMim _ (hOsub hz)
    simp only [sub_im, ofReal_im, sub_zero] at h2
    rw [hTim]
    refine ⟨fun h => ?_, h2.2.1⟩
    rcases lt_trichotomy z.im 0 with h3 | h3 | h3
    · exact absurd h (h2.2.2 h3).ne
    · exact h3
    · exact absurd h (h2.1 h3).ne'
  have hOrd : StrictMonoOn (fun z : ℝ => (T z).re) (ofReal ⁻¹' O) := by
    have hsub1 : ofReal ⁻¹' O ⊆ ofReal ⁻¹' ball x r1 := preimage_mono hOb
    have hcv : Convex ℝ (ofReal ⁻¹' ball x r1) :=
      (convex_ball x r1).linear_preimage ofRealCLM.toLinearMap
    have hder : ∀ v ∈ ofReal ⁻¹' ball x r1,
        HasDerivAt (fun z : ℝ => (T z).re) (deriv M ((v - y : ℝ) : ℂ)).re v := by
      intro v hv'
      have h2 : (v : ℂ) - y ∈ ball (w0 : ℂ) r := (hball _ hv').1
      have h3 : HasDerivAt T (deriv M ((v : ℂ) - y)) (v : ℂ) := by
        have h4 := (hMd.differentiableAt (isOpen_ball.mem_nhds h2)).hasDerivAt
        exact (h4.comp_sub_const (v : ℂ) (y : ℂ)).add_const _
      rw [ofReal_sub]
      exact h3.real_of_complex
    refine (strictMonoOn_of_deriv_pos hcv (fun v hv' => (hder v hv').continuousAt.continuousWithinAt)
      fun v hv' => ?_).mono hsub1
    have hv2 := interior_subset hv'
    rw [(hder v hv2).deriv]
    refine (hφ.deriv_schwarzReflect_pos ?_).2
    have := (hball _ hv2).1
    rwa [← ofReal_sub] at this
  have hrray : ∀ z : ℝ, (z : ℂ) ∈ ball x r1 → ∀ s : Side, z ∈ s.ray → (T z).re ∈ s.ray := by
    intro z hz s' hzs
    have h2 := (hball _ hz).2.2.2.2.2
    have e1 : 0 < x.re * z := by simpa using h2.1
    have e2 : 0 < (T x).re * (T z).re := h2.2.1
    have e3 : 0 < z * (T z).re := by
      have e4 : 0 < (x.re * z) * ((T x).re * (T z).re) := mul_pos e1 e2
      have e5 : (x.re * z) * ((T x).re * (T z).re) = (x.re * (T x).re) * (z * (T z).re) := by ring
      rw [e5] at e4
      exact pos_of_mul_pos_right e4 hsign.le
    change 0 < s'.sign * (T z).re
    have hzs' : 0 < s'.sign * z := hzs
    have e6 : 0 < (s'.sign * (T z).re) * z^2 := by
      rw [show (s'.sign * (T z).re) * z^2 = (s'.sign * z) * (z * (T z).re) by ring]
      exact mul_pos hzs' e3
    exact pos_of_mul_pos_left e6 (sq_nonneg z)
  have hNoMark : ∀ z : ℝ, (z : ℂ) ∈ O → z ≠ 0 → z ∉ w₁.marks ∧ (T z).re ∉ w₂.marks := by
    intro z hz _
    have h2 := hball _ (hOb hz)
    exact ⟨by simpa using h2.2.2.2.1, h2.2.2.2.2.1⟩
  have hLocal : ∀ z : ℝ, (z : ℂ) ∈ O → ∀ s : Side, z ∈ s.ray →
      ∃ Bn : Set ℂ, IsOpen Bn ∧ (z : ℂ) ∈ Bn ∧ Bn ⊆ O ∧
        ∀ v : ℝ, (v : ℂ) ∈ Bn → v ∈ s.ray ∧ v ∉ w₁.marks ∧ w₁.cum s |v| = w₁.cum s |z| := by
    intro z hz s' hzs
    obtain ⟨d, hd, hdsub⟩ := Metric.isOpen_iff.1 hO _ hz
    have hsr : IsOpen {w : ℂ | 0 < s'.sign * w.re} :=
      isOpen_lt continuous_const (continuous_const.mul continuous_re)
    obtain ⟨d2, hd2, hd2sub⟩ := Metric.isOpen_iff.1 hsr (z : ℂ) (show (z : ℂ) ∈ {w : ℂ | 0 < s'.sign * w.re} by
      show 0 < s'.sign * (z : ℂ).re
      rw [ofReal_re]; exact hzs)
    refine ⟨ball (z : ℂ) (min d d2), isOpen_ball, mem_ball_self (lt_min hd hd2),
      (ball_subset_ball (min_le_left _ _)).trans hdsub, fun v hv' => ?_⟩
    have hvs : v ∈ s'.ray := by
      have h := hd2sub (ball_subset_ball (min_le_right _ _) hv')
      change 0 < s'.sign * (v : ℂ).re at h
      rw [ofReal_re] at h
      exact h
    have hseg : ∀ m ∈ uIcc v z, m ∉ w₁.marks := by
      intro m hm
      have hm2 : (m : ℂ) ∈ ball (z : ℂ) (min d d2) := by
        rw [mem_ball, dist_eq_norm, ← ofReal_sub, norm_real] at hv' ⊢
        exact lt_of_le_of_lt (by
          rw [Real.norm_eq_abs, Real.norm_eq_abs]
          exact abs_sub_left_of_mem_uIcc (by rwa [uIcc_comm] at hm)) hv'
      have h2 := hball _ (hOb (hdsub (ball_subset_ball (min_le_left _ _) hm2)))
      simpa using h2.2.2.2.1
    exact ⟨hvs, hseg v left_mem_uIcc, cum_const w₁ hw₁.1 s' hvs hzs hseg⟩
  -- the heights of the two words agree
  set bJ := eSteps p J c ε with hbJ
  set bI := eSteps p I c' ε' with hbI
  have hsJ := edgeSteps_spec p J c hε
  have hsI' := edgeSteps_spec p I c' hε'
  have hval : ∀ z : ℝ, (z : ℂ) ∈ ball x r1 → z - y ∉ bJ.changes → (M ((z - y : ℝ) : ℂ)).re ∉ bI.changes →
      bJ.value (z - y) = bI.value (M ((z - y : ℝ) : ℂ)).re := by
    intro z hz n1 n2
    have h2 := hball _ hz
    have hb1 : (((z - y : ℝ)) : ℂ) ∈ ball (w0 : ℂ) r := by rw [ofReal_sub z y]; exact h2.1
    have hcl : ∀ (cc ee v : ℝ), |v + cc| < ee → max (cc - 2*ee) (min (cc + 2*ee) (-v)) = -v := by
      intro cc ee v hv'
      obtain ⟨l1, l2⟩ := abs_lt.1 hv'
      have l0 : 0 < ee := (abs_nonneg _).trans_lt hv'
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    have c1 : |(z - y) + c| < ε := by
      have := h2.2.1
      rw [← ofReal_sub, ← ofReal_add, norm_real, Real.norm_eq_abs] at this
      exact this
    have hMr : (M ((z - y : ℝ) : ℂ)).im = 0 := (hMim _ hb1).2.1 (ofReal_im _)
    have c2 : |(M ((z - y : ℝ) : ℂ)).re + c'| < ε' := by
      have := h2.2.2.1
      rw [← ofReal_sub] at this
      have h3 := Complex.abs_re_le_norm (M ((z - y : ℝ) : ℂ) + c')
      rw [add_re, ofReal_re] at h3
      exact h3.trans_lt this
    have hht := h2.2.2.2.2.2.2.2
    rw [ofReal_re] at hht
    have hΦt : Φc ((-(z - y) : ℝ) * Complex.I) = -Complex.I * M ((z - y : ℝ) : ℂ) := by
      have : ((-(z - y) : ℝ) : ℂ) * Complex.I = -Complex.I * ((z - y : ℝ) : ℂ) := by push_cast; ring
      rw [this]
      exact hext _ hb1 (by rw [ofReal_im]) (by rw [ofReal_im]; exact hm0)
    rw [hΦt] at hht
    have him1 : (-Complex.I * M ((z - y : ℝ) : ℂ)).im = -(M ((z - y : ℝ) : ℂ)).re := by simp
    rw [him1] at hht
    rw [hbJ, hbI, hsJ.2 _ n1, hsI'.2 _ n2, hcl _ _ _ c1, hcl _ _ _ c2, hht]
  have hMre : ∀ v : ℝ, (v : ℂ) - y ∈ ball (w0 : ℂ) r →
      HasDerivAt (fun t : ℝ => (M ((t - y : ℝ) : ℂ)).re) (deriv M ((v - y : ℝ) : ℂ)).re v ∧
        0 < (deriv M ((v - y : ℝ) : ℂ)).re := by
    intro v hv'
    have h4 := (hMd.differentiableAt (isOpen_ball.mem_nhds hv')).hasDerivAt
    have h5 := (h4.comp_sub_const (v : ℂ) (y : ℂ)).real_of_complex
    refine ⟨?_, (hφ.deriv_schwarzReflect_pos (by rwa [ofReal_sub v y])).2⟩
    simp only [ofReal_sub]
    exact h5
  have hlimits : ∀ z : ℝ, (z : ℂ) ∈ O →
      PiecewiseConstantBoundaryData.rightLim bJ.value (z - y) =
          PiecewiseConstantBoundaryData.rightLim bI.value (M ((z - y : ℝ) : ℂ)).re ∧
        PiecewiseConstantBoundaryData.leftLim bJ.value (z - y) =
          PiecewiseConstantBoundaryData.leftLim bI.value (M ((z - y : ℝ) : ℂ)).re := by
    intro z hz
    have hz1 := (hball _ (hOb hz)).1
    set f : ℝ → ℝ := fun t => (M ((t - y : ℝ) : ℂ)).re with hf
    obtain ⟨hd, hpos⟩ := hMre z hz1
    have hzb : ∀ᶠ v : ℝ in 𝓝 z, (v : ℂ) ∈ ball x r1 :=
      continuous_ofReal.continuousAt.eventually (isOpen_ball.mem_nhds (hOb hz))
    have hslope : ∀ᶠ v : ℝ in 𝓝[≠] z, 0 < slope f z v :=
      (hasDerivAt_iff_tendsto_slope.1 hd).eventually (lt_mem_nhds hpos)
    have hgt : Tendsto f (𝓝[>] z) (𝓝[>] (f z)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [nhdsGT_le_nhdsNE z hslope, self_mem_nhdsWithin] with v hv' hvz
      have hvz' : z < v := hvz
      rw [slope_def_field] at hv'
      have := (div_pos_iff_of_pos_right (sub_pos.2 hvz')).1 hv'
      exact sub_pos.1 this
    have hlt : Tendsto f (𝓝[<] z) (𝓝[<] (f z)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [nhdsLT_le_nhdsNE z hslope, self_mem_nhdsWithin] with v hv' hvz
      have hvz' : v < z := hvz
      rw [slope_def_field] at hv'
      rcases div_pos_iff.1 hv' with ⟨-, h6⟩ | ⟨h6, -⟩
      · exact absurd (sub_pos.1 h6) (not_lt.2 hvz'.le)
      · exact sub_neg.1 h6
    have hshift : ∀ {l : Filter ℝ} {l' : Filter ℝ}, Tendsto (fun v : ℝ => v + y) l l' →
        ∀ {P : ℝ → Prop}, (∀ᶠ v in l', P v) → ∀ᶠ t in l, P (t + y) := fun h _ hP => h.eventually hP
    have hsr : Tendsto (fun v : ℝ => v + y) (𝓝[>] (z - y)) (𝓝[>] z) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun v : ℝ => v + y) (𝓝 (z - y)) (𝓝 (z - y + y)) :=
          (continuous_id.add continuous_const).tendsto _
        rw [sub_add_cancel] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with v hv'
        have : z - y < v := hv'
        show z < v + y
        linarith
    have hsl : Tendsto (fun v : ℝ => v + y) (𝓝[<] (z - y)) (𝓝[<] z) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun v : ℝ => v + y) (𝓝 (z - y)) (𝓝 (z - y + y)) :=
          (continuous_id.add continuous_const).tendsto _
        rw [sub_add_cancel] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with v hv'
        have : v < z - y := hv'
        show v + y < z
        linarith
    have hfz : (M ((z - y : ℝ) : ℂ)).re = f z := rfl
    constructor
    · obtain ⟨aJ, haJ⟩ := steps_right bJ hsJ.1 (z - y)
      obtain ⟨aI, haI⟩ := steps_right bI hsI'.1 (f z)
      have hI2 : ∀ᶠ v : ℝ in 𝓝[>] z, bI.value (f v) = aI ∧ f v ∉ bI.changes := hgt.eventually haI
      have hzr : ∀ᶠ v : ℝ in 𝓝[>] z, (v : ℂ) ∈ ball x r1 := nhdsWithin_le_nhds hzb
      obtain ⟨t', ⟨ht1, ht2⟩, ht3⟩ := (haJ.and (hsr.eventually (hI2.and hzr))).exists
      have e := hval (t' + y) ht3.2 (by rwa [add_sub_cancel_right]) (by
        have := ht3.1.2
        simpa only [hf, add_sub_cancel_right] using this)
      rw [add_sub_cancel_right] at e
      have e2 : bI.value (M (t' : ℂ)).re = aI := by
        have := ht3.1.1
        simpa only [hf, add_sub_cancel_right] using this
      have haa : aJ = aI := by rw [← ht1, e, e2]
      rw [hfz, IGBlueprint.Lib.N8_4.rightLim_of_eventually (haJ.mono fun _ h => h.1),
        IGBlueprint.Lib.N8_4.rightLim_of_eventually (haI.mono fun _ h => h.1), haa]
    · obtain ⟨aJ, haJ⟩ := steps_left bJ hsJ.1 (z - y)
      obtain ⟨aI, haI⟩ := steps_left bI hsI'.1 (f z)
      have hI2 : ∀ᶠ v : ℝ in 𝓝[<] z, bI.value (f v) = aI ∧ f v ∉ bI.changes := hlt.eventually haI
      have hzr : ∀ᶠ v : ℝ in 𝓝[<] z, (v : ℂ) ∈ ball x r1 := nhdsWithin_le_nhds hzb
      obtain ⟨t', ⟨ht1, ht2⟩, ht3⟩ := (haJ.and (hsl.eventually (hI2.and hzr))).exists
      have e := hval (t' + y) ht3.2 (by rwa [add_sub_cancel_right]) (by
        have := ht3.1.2
        simpa only [hf, add_sub_cancel_right] using this)
      rw [add_sub_cancel_right] at e
      have e2 : bI.value (M (t' : ℂ)).re = aI := by
        have := ht3.1.1
        simpa only [hf, add_sub_cancel_right] using this
      have haa : aJ = aI := by rw [← ht1, e, e2]
      rw [hfz, IGBlueprint.Lib.N8_4.leftLim_of_eventually (haJ.mono fun _ h => h.1),
        IGBlueprint.Lib.N8_4.leftLim_of_eventually (haI.mono fun _ h => h.1), haa]
  have hCum : ∀ z : ℝ, (z : ℂ) ∈ O → ∀ s : Side, z ∈ s.ray → w₁.cum s |z| = w₂.cum s |(T z).re| := by
    intro z hz s' hzs
    have hTz := hrray z (hOb hz) s' hzs
    have hTre : (T z).re = (M ((z - y : ℝ) : ℂ)).re + y' := by
      rw [ofReal_sub]; simp [hT]
    have hl := hlimits z hz
    have hzs' : 0 < s'.sign * z := hzs
    have hTz' : 0 < s'.sign * (T z).re := hTz
    cases s' with
    | right =>
      have hz0 : 0 < z := by simpa [Side.sign] using hzs'
      have hT0 : 0 < (T z).re := by simpa [Side.sign] using hTz'
      have e1 : -y + z = z - y := by ring
      have e2 : -y' + (T z).re = (M ((z - y : ℝ) : ℂ)).re := by rw [hTre]; ring
      rw [abs_of_pos hz0, abs_of_pos hT0, hw₁d, hw₂d]
      rw [N5_2.right_cum_height hk hsJ.1 (-y) (pathAngle p true) hz0.le,
        N5_2.right_cum_height hk hsI'.1 (-y') (pathAngle p true) hT0.le, e1, e2]
      exact congrArg (fun t => Sec4.cumWeightRight p.q (t + pathAngle p true * chiC p.q)) hl.1
    | left =>
      have hz0 : z < 0 := by simpa [Side.sign] using hzs'
      have hT0 : (T z).re < 0 := by simpa [Side.sign] using hTz'
      have e1 : -y - -z = z - y := by ring
      have e2 : -y' - -(T z).re = (M ((z - y : ℝ) : ℂ)).re := by rw [hTre]; ring
      rw [abs_of_neg hz0, abs_of_neg hT0, hw₁d, hw₂d]
      rw [N5_2.left_cum_height hk hsJ.1 (-y) (pathAngle p true) (neg_nonneg.2 hz0.le),
        N5_2.left_cum_height hk hsI'.1 (-y') (pathAngle p true) (neg_nonneg.2 hT0.le), e1, e2]
      exact congrArg (fun t => Sec4.cumWeightLeft p.q (t + pathAngle p true * chiC p.q)) hl.2
  -- the two fields
  have hField : let V : Window := ⟨O ∩ QuantumZipper.H, hO.inter QuantumZipper.isOpen_H⟩
      restrictField V (pullAdd hWin (fun z => z + ((-y : ℝ) : ℂ)) (fun _ => pathAngle p true * chi p.q) g) =
        coordField V T θ (chi p.q) (pullAdd hWin (fun z => z + ((-y' : ℝ) : ℂ))
          (fun _ => pathAngle p true * chi p.q) g') := by
    intro V
    have hVO : ∀ z ∈ points V, z ∈ O ∧ 0 < z.im := fun z hz => hz
    set sh : ℂ → ℂ := fun z => z + ((-y : ℝ) : ℂ) with hsh
    set sh' : ℂ → ℂ := fun z => z + ((-y' : ℝ) : ℂ) with hsh'
    set K0 : ℂ → ℝ := fun _ => pathAngle p true * chi p.q with hK0
    set F_J : ℂ → ℂ := fun ζ => localCoord (J.logPoint ∘ value) (-Complex.I*ζ) with hFJ
    set F_I : ℂ → ℂ := fun ζ => localCoord (I.logPoint ∘ value) (-Complex.I*ζ) with hFI
    set adJ : ℂ → ℝ := fun ζ => -γ p*(J.diskLift (-Complex.I*ζ)).im - chi p.q*J.diskTurn (-Complex.I*ζ)
      + π*chi p.q/2 with hadJ
    set adI : ℂ → ℝ := fun ζ => -γ p*(I.diskLift (-Complex.I*ζ)).im - chi p.q*I.diskTurn (-Complex.I*ζ)
      + π*chi p.q/2 with hadI
    obtain ⟨-, hJd, hJi, hJm, hJh⟩ := edge_chart p J (edgeFacts_marked p J hJ)
      (m := c) (ρ := ε) (by linarith [min_le_left π J.modulus, min_le_right π J.modulus])
    obtain ⟨-, hId, hIi, hIm, hIh⟩ := edge_chart p I (edgeFacts_marked p I hI)
      (m := c') (ρ := ε') (by linarith [min_le_left π I.modulus, min_le_right π I.modulus])
    rw [← halfDisc_eq] at hJd hJi hJm hJh hId hIi hIm hIh
    have hJc : ContinuousOn adJ (points (halfDisc c ε)) := fun z hz => by
      have := (hJh z hz).1.continuousAt.neg
      simp only [Pi.neg_def, neg_neg] at this
      exact this.continuousWithinAt
    have hIc : ContinuousOn adI (points (halfDisc c' ε')) := fun z hz => by
      have := (hIh z hz).1.continuousAt.neg
      simp only [Pi.neg_def, neg_neg] at this
      exact this.continuousWithinAt
    have hhd : ∀ (cc ee : ℝ) (ζ : ℂ), 0 < ζ.im → ‖ζ + cc‖ < ee → ζ ∈ points (halfDisc cc ee) := by
      intro cc ee ζ h1' h2'
      have hop : IsOpen {ζ : ℂ | 0 < ζ.im ∧ ‖ζ+cc‖ < ee} :=
        (isOpen_lt continuous_const continuous_im).inter
          (isOpen_lt (continuous_id.add continuous_const).norm continuous_const)
      show ζ ∈ interior {ζ : ℂ | 0 < ζ.im ∧ ‖ζ+cc‖ < ee}
      rw [hop.interior_eq]; exact ⟨h1', h2'⟩
    have hshm : MapsTo sh (points V) (points (halfDisc c ε)) := by
      intro z hz
      have e : sh z = z - y := by rw [hsh]; push_cast; ring
      have h2 := hball z (hOb (hVO z hz).1)
      rw [e]
      exact hhd _ _ _ (by simpa using (hVO z hz).2) h2.2.1
    have hMsm : MapsTo (fun z => sh' (T z)) (points V) (points (halfDisc c' ε')) := by
      intro z hz
      show sh' (T z) ∈ points (halfDisc c' ε')
      have e : sh' (T z) = M (z - y) := by simp only [hsh', hT]; push_cast; ring
      have h2 := hball z (hOb (hVO z hz).1)
      rw [e]
      exact hhd _ _ _ ((hMim _ h2.1).1 (by simpa using (hVO z hz).2)) h2.2.2.1
    have hshd : DifferentiableOn ℂ sh (points V) := (differentiable_id.add_const _).differentiableOn
    have hshi : InjOn sh (points V) := fun _ _ _ _ e => add_right_cancel e
    have hshd' : ∀ W : Set ℂ, DifferentiableOn ℂ sh' W := fun W => (differentiable_id.add_const _).differentiableOn
    have hshi' : ∀ W : Set ℂ, InjOn sh' W := fun W _ _ _ _ e => add_right_cancel e
    have hTdV : DifferentiableOn ℂ T (points V) := hTd.mono fun z hz => hOb (hVO z hz).1
    have hTiV : InjOn T (points V) := hTi.mono fun z hz => hOb (hVO z hz).1
    have hθc : ContinuousOn (fun z => -chi p.q * θ z) (points V) :=
      continuousOn_const.mul (hθ.1.mono fun z hz => (hVO z hz).1)
    have hhW : points (halfDisc c ε) ⊆ points hWin := fun z hz => by
      have : z ∈ points (halfDisc c ε) := hz
      rw [halfDisc_eq] at this
      exact this.2
    have hhW' : points (halfDisc c' ε') ⊆ points hWin := fun z hz => by
      have : z ∈ points (halfDisc c' ε') := hz
      rw [halfDisc_eq] at this
      exact this.2
    have hwin : J.window ≤ I.window := window_le_of_reads hI hJ hv
    -- the side of `J`
    have L1 : restrictField V (pullAdd hWin sh K0 g) = pullAdd V sh K0 g := by
      have hVW : V ≤ hWin := fun z hz => by
        exact (hVO z hz).2
      refine N21_2.restrictField_pullAdd hVW
        (differentiable_id.add_const _).differentiableOn (fun _ _ _ _ e => add_right_cancel e)
        (fun z hz => ?_) continuousOn_const g
      have hz' : 0 < z.im := hz
      show 0 < (sh z).im
      simpa [hsh] using hz'
    have L2 : pullAdd V sh K0 g = pullAdd V sh K0 (J.edgeField p (restrictField J.window h) c ε) := by
      rw [← sa.field]
      exact (N27_1.pullAdd_restrict_input hhW hshd hshi hshm continuousOn_const g).symm
    have L3 : pullAdd V sh K0 (J.edgeField p (restrictField J.window h) c ε) =
        pullAdd V (F_J ∘ sh) (fun z => adJ (sh z) + K0 z) (restrictField J.window h) :=
      N4_6FieldCompose.pullAdd_comp hJd hJi hJm hJc hshd hshi hshm continuousOn_const _
    have L4 : pullAdd V (F_J ∘ sh) (fun z => adJ (sh z) + K0 z) (restrictField J.window h) =
        pullAdd V (F_J ∘ sh) (fun z => adJ (sh z) + K0 z) h := by
      refine N27_1.pullAdd_restrict_input hwin (hJd.comp hshd hshm) (hJi.comp hshi hshm) (hJm.comp hshm) ?_ h
      exact (hJc.comp hshd.continuousOn hshm).add continuousOn_const
    -- the side of `I`
    have R1 : pullAdd V T (fun z => -chi p.q * θ z) (pullAdd hWin sh' K0 g') =
        pullAdd V (sh' ∘ T) (fun z => K0 (T z) + -chi p.q * θ z) g' := by
      refine N4_6FieldCompose.pullAdd_comp (hshd' _) (hshi' _) (fun z hz => ?_) continuousOn_const
        hTdV hTiV (fun z hz => ?_) hθc g'
      · have hz' : 0 < z.im := hz
        show 0 < (sh' z).im
        simpa [hsh'] using hz'
      · exact hTH ⟨(hVO z hz).1, (hVO z hz).2⟩
    have hsTd : DifferentiableOn ℂ (sh' ∘ T) (points V) := (hshd' univ).comp hTdV (mapsTo_univ _ _)
    have hsTi : InjOn (sh' ∘ T) (points V) := (hshi' univ).comp hTiV (mapsTo_univ _ _)
    have hcc : ContinuousOn (fun z => K0 (T z) + -chi p.q * θ z) (points V) := continuousOn_const.add hθc
    have R2 : pullAdd V (sh' ∘ T) (fun z => K0 (T z) + -chi p.q * θ z) g' =
        pullAdd V (sh' ∘ T) (fun z => K0 (T z) + -chi p.q * θ z) (I.edgeField p h c' ε') := by
      rw [← sb.field]
      exact (N27_1.pullAdd_restrict_input hhW' hsTd hsTi hMsm hcc g').symm
    have R3 : pullAdd V (sh' ∘ T) (fun z => K0 (T z) + -chi p.q * θ z) (I.edgeField p h c' ε') =
        pullAdd V (F_I ∘ (sh' ∘ T)) (fun z => adI ((sh' ∘ T) z) + (K0 (T z) + -chi p.q * θ z)) h :=
      N4_6FieldCompose.pullAdd_comp hId hIi hIm hIc hsTd hsTi hMsm hcc _
    show restrictField V (pullAdd hWin sh K0 g) =
      pullAdd V T (fun z => -chi p.q * θ z) (pullAdd hWin sh' K0 g')
    rw [L1, L2, L3, L4, R1, R2, R3]
    have key : ∀ z ∈ points V, -Complex.I * sh z ∈ J.openStrip ∧
        Φ (-Complex.I * sh z) = -Complex.I * (sh' ∘ T) z ∧
        J.diskLift (-Complex.I * sh z) = I.diskLift (-Complex.I * (sh' ∘ T) z) ∧
        J.diskTurn (-Complex.I * sh z) = θ z + I.diskTurn (-Complex.I * (sh' ∘ T) z) := by
      intro z hz
      have e : sh z = z - y := by rw [hsh]; push_cast; ring
      have e' : (sh' ∘ T) z = M (z - y) := by simp only [Function.comp_apply, hsh', hT]; push_cast; ring
      rw [e, e']
      exact hrel _ ⟨by
        show 0 < (z - (y : ℂ)).im
        simpa using (hVO z hz).2, hOsub (hVO z hz).1⟩
    refine IGBlueprint.Lib.N14_1.pullAdd_congrOn (fun z hz => ?_) (fun z hz => ?_) h
    · obtain ⟨k1, k2, -, -⟩ := key z hz
      show value (J.logPoint (-Complex.I * sh z)) = value (I.logPoint (-Complex.I * (sh' ∘ T) z))
      rw [← (hv _ k1).2, k2]
    · obtain ⟨-, -, k3, k4⟩ := key z hz
      simp only [hadJ, hadI, hK0, k3, k4]
      ring
  obtain ⟨t1, v1, w1, ht1, ht1P, hPt, hQt, hend, himgab⟩ :=
    half_stopped_arc_extend (k := p.q) sa.usual.gen sb.usual.gen sa.usual.cont sb.usual.cont sa.usual.zero
      sb.usual.zero sa.usual.top sb.usual.top sa.usual.stage sb.usual.stage sa.usual.simple sb.usual.simple
      hw₁ hw₂ sa.usual.restart sb.usual.restart sa.usual.force sb.usual.force hO (T := T) (hTd.mono hOb)
      (hTi.mono hOb) hTH hTR hOrd (fun z hz s' hzs => hrray z (hOb hz) s' hzs) hθ hθR hField hNoMark hCum hLocal
      (G := G) (S := S) (E := E) hReady hTest hCode (P0 := P0) (P := P) (Q := Q) (φ := ff) hfm hfmaps hfs hfP hOa hOb'
      hOret (fun τ hτ => hfT τ ⟨hτ.1.le, hτ.2⟩) (x := P) ⟨hP0P, le_rfl⟩ haP
      (fun τ hτ => absurd (hτ.1.trans_le hτ.2) (lt_irrefl _))
  -- from the launch back to `H`
  have ht1m : t1 ∈ Icc P0 P := ⟨ht1.1.le, ht1.2⟩
  have hevR : ∀ᶠ τ in 𝓝 P, a.η τ ∈ ball x r1 ∧ τ < t1 + v1 :=
    (hηac.continuousAt.eventually (isOpen_ball.mem_nhds (mem_ball_self hr1))).and (gt_mem_nhds hPt)
  obtain ⟨d, hd, hdb⟩ := Metric.eventually_nhds_iff_ball.1 hevR
  set R : ℝ≥0 := P + (d/2).toNNReal with hRdef
  have hPR : P < R := lt_add_of_pos_right _ (Real.toNNReal_pos.2 (half_pos hd))
  have hRco : (R : ℝ) = P + d/2 := by
    rw [hRdef, NNReal.coe_add, Real.coe_toNNReal _ (half_pos hd).le]
  have hRn : ∀ τ ∈ Icc P R, a.η τ ∈ ball x r1 ∧ τ < t1 + v1 := by
    intro τ hτ
    refine hdb τ ?_
    have h2 := NNReal.coe_le_coe.2 hτ.1
    have h3 := NNReal.coe_le_coe.2 hτ.2
    rw [hRco] at h3
    rw [mem_ball, NNReal.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hRball : ∀ τ ∈ Icc (t1 : ℝ) R, a.η τ.toNNReal ∈ ball x r1 := by
    intro τ hτ
    have h2 : t1 ≤ τ.toNNReal := by
      have := Real.toNNReal_le_toNNReal hτ.1
      rwa [Real.toNNReal_coe] at this
    have h3 : τ.toNNReal ≤ R := by
      have := Real.toNNReal_le_toNNReal hτ.2
      rwa [Real.toNNReal_coe] at this
    rcases le_total τ.toNNReal P with h4 | h4
    · exact hτball _ ⟨ht1.1.le.trans h2, h4⟩
    · exact (hRn _ ⟨h4, h3⟩).1
  have ht1R : (t1 : ℝ) ≤ R := NNReal.coe_le_coe.2 (ht1.2.trans hPR.le)
  have hhT2 := hTaη (t1 : ℝ) R t1.2 hRball
  have hbw : ((ff t1 : ℝ≥0) : ℝ) ≤ ((ff t1 + w1 : ℝ≥0) : ℝ) := NNReal.coe_le_coe.2 le_self_add
  obtain ⟨m2, hm2c, hm2m, hm2maps, hm2e, -⟩ := arc_corr (f := fun τ : ℝ => b.η τ.toNNReal)
    (g := fun τ : ℝ => T (a.η τ.toNNReal)) hbw ht1R hbn.continuousOn
    (hbni _ _ (ff t1).2) hhT2.1 hhT2.2 (fun τ hτ => by
      have h2 : t1 ≤ τ.toNNReal := by
        have := Real.toNNReal_le_toNNReal hτ.1
        rwa [Real.toNNReal_coe] at this
      have h3 : τ.toNNReal ≤ R := by
        have := Real.toNNReal_le_toNNReal hτ.2
        rwa [Real.toNNReal_coe] at this
      have h4 : T (a.η τ.toNNReal) ∈ b.η '' Icc (ff t1) (ff t1 + w1) := by
        rw [← himgab]
        exact mem_image_of_mem _ (mem_image_of_mem _ ⟨h2, h3.trans (hRn R ⟨hPR.le, le_rfl⟩).2.le⟩)
      obtain ⟨z, hz, e⟩ := h4
      refine ⟨(z : ℝ), ⟨NNReal.coe_le_coe.2 hz.1, NNReal.coe_le_coe.2 hz.2⟩, ?_⟩
      simp only [Real.toNNReal_coe]
      exact e)
    (by simp only [Real.toNNReal_coe]; exact hfT t1 ht1m)
  have hm2e' : ∀ τ ∈ Icc (t1 : ℝ) (R : ℝ), b.η (m2 τ).toNNReal = T (a.η τ.toNNReal) := hm2e
  have hPt1R : (P : ℝ) ∈ Icc (t1 : ℝ) R := ⟨NNReal.coe_le_coe.2 ht1.2, NNReal.coe_le_coe.2 hPR.le⟩
  have hm2P : m2 P = Q := by
    have h2 : 0 ≤ m2 P := (ff t1).2.trans (hm2maps hPt1R).1
    refine hbni 0 (max (m2 P) Q) le_rfl ⟨h2, le_max_left _ _⟩ ⟨Q.2, le_max_right _ _⟩ ?_
    beta_reduce
    rw [hm2e' _ hPt1R]
    simp only [Real.toNNReal_coe]
    exact hTP
  -- a short time of `H` after the contact
  have hHfin : ∀ v ∈ Icc (0 : ℝ) 1, H.run v = pt (value (H.run v)) ∧
      (value (H.run v)).re ∈ Ico 0 J.modulus := by
    intro v hv'
    rcases htr (mem_image_of_mem _ hv') with ⟨z, hz, e⟩ | ⟨z, hz, e⟩
    · rw [← e]; exact ⟨rfl, hz.1.le, hz.2⟩
    · rw [← e]
      have hz' : z.re = 0 := hz
      exact ⟨rfl, hz'.ge, show z.re < J.modulus by rw [hz']; exact hm0⟩
  have hevH : ∀ᶠ v in 𝓝[Icc (0 : ℝ) 1] s, ‖Complex.I * value (H.run v) - w0‖ < r := by
    have hvc : ContinuousAt value (H.run s) := by
      rw [(hHfin s hsI).1]
      exact OnePoint.continuousAt_coe.2 continuousAt_id
    have h2 : ContinuousWithinAt (fun v => Complex.I * value (H.run v)) (Icc (0 : ℝ) 1) s :=
      (hvc.comp_continuousWithinAt (hHc s hsI)).const_mul _
    have h3 : Tendsto (fun v => ‖Complex.I * value (H.run v) - w0‖) (𝓝[Icc (0 : ℝ) 1] s)
        (𝓝 ‖Complex.I * value (H.run s) - w0‖) := (h2.tendsto.sub_const _).norm
    refine h3.eventually (gt_mem_nhds ?_)
    have : Complex.I * value (H.run s) - w0 = 0 := by
      rw [hvs, ← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul, sub_self]
    rwa [this, norm_zero]
  obtain ⟨d3, hd3, hd3'⟩ := Metric.mem_nhdsWithin_iff.1 hevH
  set vv : ℝ := s + min d3 (1-s) / 2 with hvv
  have hmin3 : 0 < min d3 (1-s) := lt_min hd3 (by linarith)
  have hsvv : s < vv := by rw [hvv]; linarith
  have hvv1 : vv < 1 := by rw [hvv]; linarith [min_le_right d3 (1-s)]
  have hvvI : Icc s vv ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hsI.1 hvv1.le
  have hHnear : ∀ v ∈ Icc s vv, ‖Complex.I * value (H.run v) - w0‖ < r := by
    intro v hv'
    refine hd3' ⟨?_, hvvI hv'⟩
    rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hv'.1)]
    have h2 := hv'.2
    rw [hvv] at h2
    linarith [min_le_left d3 (1-s)]
  have hvvm : vv ∈ Icc (0 : ℝ) 1 := ⟨hsI.1.trans hsvv.le, hvv1.le⟩
  have htvv : t < κ vv := hκm hsI hvvm hsvv
  set x1 : ℝ := min (κ vv) ((t + b_)/2) with hx1
  have htx1 : t < x1 := lt_min htvv (by linarith)
  have hx1b : x1 < b_ := (min_le_right _ _).trans_lt (by linarith)
  have hx1I : x1 ∈ Icc a_ b_ := ⟨hat.le.trans htx1.le, hx1b.le⟩
  have htx1s : Icc t x1 ⊆ Icc a_ b_ := Icc_subset_Icc hat.le hx1b.le
  have hρx1 : ρ < gg x1 := hgm htI hx1I htx1
  have hQco : (Q : ℝ) = σ' ρ := Real.coe_toNNReal _ (hσnn' ρ hρI)
  have hQx1 : (Q : ℝ) < σ' (gg x1) := by rw [hQco]; exact hσm' hρI (hgI01 _ hx1I) hρx1
  -- a short time of the edge line after the contact
  have hσq : σ q = P := (Real.coe_toNNReal _ (hσnn q hqI)).symm
  have hevσ : ∀ᶠ u in 𝓝[unitInterval] q, σ u < R := by
    refine (hσc q hqI).tendsto.eventually (gt_mem_nhds ?_)
    rw [hσq]; exact NNReal.coe_lt_coe.2 hPR
  obtain ⟨d4, hd4, hd4'⟩ := Metric.mem_nhdsWithin_iff.1 hevσ
  set V0 : ℝ := q + min d4 (1-q) / 2 with hV0
  have hmin4 : 0 < min d4 (1-q) := lt_min hd4 (by linarith)
  have hqV0 : q < V0 := by rw [hV0]; linarith
  have hV01 : V0 < 1 := by rw [hV0]; linarith [min_le_right d4 (1-q)]
  have hV0I : Icc q V0 ⊆ unitInterval := Icc_subset_Icc hqI.1 hV01.le
  have hσR : ∀ u ∈ Icc q V0, σ u ∈ Icc (P : ℝ) R := by
    intro u hu
    refine ⟨hσq ▸ hσm.monotoneOn hqI (hV0I hu) hu.1, le_of_lt (hd4' ⟨?_, hV0I hu⟩)⟩
    rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hu.1)]
    have h2 := hu.2
    rw [hV0] at h2
    linarith [min_le_left d4 (1-q)]
  have hPt1 : (t1 : ℝ) ≤ P := NNReal.coe_le_coe.2 ht1.2
  have hσt1 : MapsTo σ (Icc q V0) (Icc (t1 : ℝ) R) := fun u hu => ⟨hPt1.trans (hσR u hu).1, (hσR u hu).2⟩
  have hmσc : ContinuousOn (fun u => m2 (σ u)) (Icc q V0) := hm2c.comp (hσc.mono hV0I) hσt1
  have hqV0m : q ∈ Icc q V0 := ⟨le_rfl, hqV0.le⟩
  have hevm : ∀ᶠ u in 𝓝[Icc q V0] q, m2 (σ u) < σ' (gg x1) := by
    refine (hmσc q hqV0m).tendsto.eventually (gt_mem_nhds ?_)
    rw [hσq, hm2P]; exact hQx1
  obtain ⟨d5, hd5, hd5'⟩ := Metric.mem_nhdsWithin_iff.1 hevm
  set V : ℝ := q + min d5 (V0-q) / 2 with hV
  have hmin5 : 0 < min d5 (V0-q) := lt_min hd5 (by linarith)
  have hqV : q < V := by rw [hV]; linarith
  have hVV0 : V < V0 := by rw [hV]; linarith [min_le_right d5 (V0-q)]
  have hqVs : Icc q V ⊆ Icc q V0 := Icc_subset_Icc_right hVV0.le
  have hVm : V ∈ Icc q V := ⟨hqV.le, le_rfl⟩
  have hqm : q ∈ Icc q V := ⟨le_rfl, hqV.le⟩
  have hmV : m2 (σ V) < σ' (gg x1) := by
    refine hd5' ⟨?_, hqVs hVm⟩
    rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hqV.le), hV]
    linarith [min_le_left d5 (V0-q)]
  have hmσm : StrictMonoOn (fun u => m2 (σ u)) (Icc q V) := fun u hu u' hu' h =>
    hm2m (hσt1 (hqVs hu)) (hσt1 (hqVs hu')) (hσm (hV0I (hqVs hu)) (hV0I (hqVs hu')) h)
  have hmq : m2 (σ q) = Q := by rw [hσq, hm2P]
  -- the two lines agree
  have key : ∀ u ∈ Icc q V, ∀ v ∈ Icc s vv, ∀ z ∈ Icc a_ b_, κ v = z → σ' (gg z) = m2 (σ u) →
      H.run v = EJ.run u := by
    intro u hu v hv' z hz hκv hσz
    have huI : u ∈ unitInterval := hV0I (hqVs hu)
    have hσu := hσt1 (hqVs hu)
    have hζb : a.η (σ u).toNNReal - (y : ℂ) ∈ ball (w0 : ℂ) r := (hball _ (hRball _ hσu)).1
    set ζ : ℂ := a.η (σ u).toNNReal - y with hζ
    have e1 : A.run z = pt (-Complex.I * M ζ) := by
      rw [← hgR z hz, hBrun _ (hgI01 z hz), hσz, hm2e' _ hσu]
      show pt (-Complex.I * (M ζ + y' - y')) = _
      rw [add_sub_cancel_right]
    rw [← hκv, hκ v (hvvI hv')] at e1
    have e2 : Φc (value (H.run v)) = -Complex.I * M ζ := OnePoint.coe_injective e1
    obtain ⟨hfin, hre⟩ := hHfin v (hvvI hv')
    set w : ℂ := value (H.run v) with hw
    set ζ' : ℂ := Complex.I * w with hζ'
    have hζ'b : ζ' ∈ ball (w0 : ℂ) r := by
      rw [mem_ball, dist_eq_norm]; exact hHnear v hv'
    have hζ'im : ζ'.im = w.re := by simp [hζ']
    have hw' : -Complex.I * ζ' = w := by
      rw [hζ', ← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul]
    have e3 := hext ζ' hζ'b (hζ'im ▸ hre.1) (hζ'im ▸ hre.2)
    rw [hw', e2] at e3
    have e4 : ζ = ζ' := hMi hζb hζ'b (mul_left_cancel₀ (neg_ne_zero.2 I_ne_zero) e3)
    rw [hfin, hErun u huI, ← hw', ← e4]
  have hex : ∀ u ∈ Icc q V, ∃ v ∈ Icc s vv, ∃ z ∈ Icc t x1, κ v = z ∧ σ' (gg z) = m2 (σ u) := by
    intro u hu
    have h2 : m2 (σ u) ∈ Icc (σ' ρ) (σ' (gg x1)) := by
      constructor
      · rw [← hQco, ← hmq]; exact hmσm.monotoneOn hqm hu hu.1
      · exact (hmσm.monotoneOn hu hVm hu.2).trans hmV.le
    have hρs : Icc ρ (gg x1) ⊆ unitInterval := Icc_subset_Icc hρI.1 (hgI01 _ hx1I).2
    obtain ⟨ρu, hρu, e1⟩ := intermediate_value_Icc hρx1.le (hσc'.mono hρs) h2
    obtain ⟨z, hz, e2⟩ := intermediate_value_Icc htx1.le (hgc.mono htx1s) hρu
    have h3 : z ∈ Icc (κ s) (κ vv) := ⟨hz.1, hz.2.trans (min_le_left _ _)⟩
    obtain ⟨v, hv', e3⟩ := intermediate_value_Icc hsvv.le (hκc.mono hvvI) h3
    exact ⟨v, hv', z, hz, e3, by rw [e2, e1]⟩
  obtain ⟨vV, hvV, zV, hzV, hκV, hσV⟩ := hex V hVm
  have hvVI : vV ∈ Icc (0 : ℝ) 1 := hvvI hvV
  have htzV : t < zV := by
    refine lt_of_le_of_ne hzV.1 fun h => ?_
    have h2 : m2 (σ q) < m2 (σ V) := hmσm hqm hVm hqV
    rw [hmq, ← hσV, ← h, ← hρ, ← hQco] at h2
    exact lt_irrefl _ h2
  have hsvV : s < vV := by
    have : κ s < κ vV := by rw [hκV]; exact htzV
    exact (hκm.lt_iff_lt hsI hvVI).1 this
  refine ⟨vV, ⟨hsvV, hvVI.2⟩, V, ⟨hqV, (hVV0.trans hV01).le⟩, ?_⟩
  apply Subset.antisymm
  · rintro _ ⟨v, hv', rfl⟩
    have hv2 : v ∈ Icc s vv := ⟨hv'.1, hv'.2.trans hvV.2⟩
    set z := κ v with hz
    have hz1 : t ≤ z := hκm.monotoneOn hsI (hvvI hv2) hv'.1
    have hz2 : z ≤ zV := by rw [← hκV]; exact hκm.monotoneOn (hvvI hv2) hvVI hv'.2
    have hzab : z ∈ Icc a_ b_ := ⟨hat.le.trans hz1, hz2.trans (htx1s hzV).2⟩
    have h2 : σ' (gg z) ∈ Icc (m2 (σ q)) (m2 (σ V)) := by
      constructor
      · rw [hmq, hQco]
        exact hσm'.monotoneOn hρI (hgI01 _ hzab) (hgm.monotoneOn htI hzab hz1)
      · rw [← hσV]
        exact hσm'.monotoneOn (hgI01 _ hzab) (hgI01 _ (htx1s hzV))
          (hgm.monotoneOn hzab (htx1s hzV) hz2)
    obtain ⟨u, hu, e⟩ := intermediate_value_Icc hqV.le (hmσc.mono hqVs) h2
    exact ⟨u, hu, (key u hu v hv2 z hzab hz.symm e.symm).symm⟩
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨v, hv', z, hz, hκv, hσz⟩ := hex u hu
    have hzab := htx1s hz
    have hz2 : z ≤ zV := by
      have h2 : σ' (gg z) ≤ σ' (gg zV) := by
        rw [hσz, hσV]; exact hmσm.monotoneOn hu hVm hu.2
      exact (hgm.le_iff_le hzab (htx1s hzV)).1
        ((hσm'.le_iff_le (hgI01 _ hzab) (hgI01 _ (htx1s hzV))).1 h2)
    have h3 : v ≤ vV := (hκm.le_iff_le (hvvI hv') hvVI).1 (by rw [hκv, hκV]; exact hz2)
    exact ⟨v, ⟨hv'.1, h3⟩, key u hu v hv' z hzab hκv hσz⟩

end IGBlueprint.Root79Line2
