import IGBlueprint.Lib.N72_7FinCccWrd
import IGBlueprint.Lib.N72_7FinAcv

/-!
# Node 72.7, `CcpCut`: the windows for a target which is a mark

`WinStep` has the point `y` fixed and all marks below the half disc. Here the target `A` is the last mark, random, and marks may sit at `A` and at the tip. The maps `mpF` of the windows
do not see `y`, so countably many windows serve all `A` and `ρ`. `Wf`: the words of the windows. `rc_fib`: for each word (adapted from `rl_fib`). `csees`: from rational times to the time `s`
(adapted from `sees_of`; the path does not hit `cis A` before `s`). `win_all`: the windows.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical ComplexConjugate

namespace IGBlueprint.Lib.N72_7Fin.Ccc

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit)
open IGBlueprint.Lib.N72_5Fin (opb)
open IGBlueprint.Lib.N72_7Fin.Acn
open IGBlueprint.Lib.N72_2Fin.Fo
open IGBlueprint.Lib.N24_1Fin hiding Geo cH XF

variable {p : ConeProfile} {A ρ e : ℝ} {b : CircleWord} {l : List ℂ} {M c : ℝ} {r : Radial}

/-! ### The words of the windows -/

/-- All marks lie from the tip to the far point. -/
structure Wf (p : ConeProfile) (e : ℝ) (b : CircleWord) : Prop where
  legal : b.legal
  tot : b.total = p.c
  trn : ∀ i, b.turns i = 0
  lo : ∀ i, b.w ≤ b.v i
  hi : ∀ i, b.v i < b.w + e

theorem CFar.wf (h0 : 0 < ρ) (h : CFar p A ρ e b) : Wf p e b := ⟨h.wd.legal, h.wd.tot, h.wd.trn, h.wd.lo, fun i => by linarith [h.le h0 i, h.lo]⟩

theorem CFar.ioo (h0 : 0 < ρ) (h : CFar p A ρ e b) : e ∈ Ioo 0 (2 * π) := ⟨by linarith [h.lo, h.wd.gap], h.hi⟩

theorem wf_mset (p : ConeProfile) (e : ℝ) : MeasurableSet {b : CircleWord | Wf p e b} := by
  have h1 : Measurable fun q : ℝ × (ℝ × ℝ × ℤ) => q.2.1 := measurable_snd.fst
  have a1 := sum_meas (f := fun _ d => d.2.1) measurable_snd.snd.fst
  have a2 := all_meas (P := fun _ d => d.2.2 = 0) (measurable_snd.snd.snd (measurableSet_singleton 0))
  have a3 := all_meas (P := fun w d => w ≤ d.1) (measurableSet_le measurable_fst h1)
  have a4 := all_meas (P := fun w d => d.1 < w + e) (measurableSet_lt h1 (measurable_fst.add_const _))
  have q : {b : CircleWord | Wf p e b} = {b | b.legal} ∩ {b | ∑ i : b.Idx, (b.data.get i).2.1 = p.c} ∩ {b | ∀ i : b.Idx, (b.data.get i).2.2 = 0} ∩
      {b | ∀ i : b.Idx, b.w ≤ (b.data.get i).1} ∩ {b | ∀ i : b.Idx, (b.data.get i).1 < b.w + e} := by
    ext b
    exact ⟨fun h => ⟨⟨⟨⟨h.legal, h.tot⟩, h.trn⟩, h.lo⟩, h.hi⟩, fun ⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩ => ⟨k1, k2, k3, k4, k5⟩⟩
  rw [q]
  exact (((legal_meas.inter (measurableSet_eq_fun a1 measurable_const)).inter a2).inter a3).inter a4

theorem Wf.marks (he : e ∈ Ioo 0 (2 * π)) (h : Wf p e b) (i : b.Idx) : cis (b.v i) ≠ (opb b e).poleImage := fun hq => by
  rw [pole_opb] at hq
  have h1 := h.lo i
  have h2 := h.hi i
  have := cis_inj hq (abs_lt.2 ⟨by linarith [he.2], by linarith [he.1, Real.pi_pos]⟩)
  linarith

theorem Wf.geo (he : e ∈ Ioo 0 (2 * π)) (h : Wf p e b) (hw : Pw (ze e) l M c) : Geo (wn b e l M c) := geo_wp hw h.legal.1 fun i => h.marks he i

theorem Wf.wlegal (he : e ∈ Ioo 0 (2 * π)) (h : Wf p e b) : (opb b e).word.legal := N72_2Fin.Fo.word_legal (ze_im he) (h.marks he) h.legal

/-- (ADAPTED COPY of `Acn.mpF_eq`.) -/
theorem cmpF_eq (he : e ∈ Ioo 0 (2 * π)) (h : Wf p e b) (g : Geo (wn b e l M c)) (x : DiskField) : mpF p e l M c (b, x) = XF g p.K (-p.b) p.C x := by
  rw [XF_pull]
  refine N14_1.pullAdd_congrOn (fun z _ => rfl) (fun w hw => ?_) x
  have hwi : 0 < w.im := hw
  have e3 : (wn b e l M c).a.strength p.K = p.circular.strength p.K := strength_eq h.tot p.K
  have e4 : (wn b e l M c).word.mean p.K w = lHarm p.K (wn b e l M c).a.ρ (Rt (wn b e l M c).toOpening) (wn b e l M c).location w := word_mean_eq (gb g) p.K hwi
  have ep : (wn b e l M c).pivot = e := by
    obtain ⟨a1, a2⟩ := pivot_spec (wn b e l M c).toOpening g.z_pos
    have a3 : cis (b.w + (wn b e l M c).pivot) = cis (b.w + e) := by
      rw [← pole_opb b e, ← show th0 (wn b e l M c).toOpening = b.w + (wn b e l M c).pivot from rfl]; exact a2
    have := cis_inj a3 (abs_lt.2 ⟨by linarith [a1.1, he.2], by linarith [a1.2, he.1]⟩)
    linarith
  have eo : ∀ i, b.offset i = 0 := fun i => by
    unfold CircleWord.offset; rw [h.trn i]; simp
  have ec : calC (wn b e l M c).toOpening p.K p.C 0 = p.C + π / √p.K - (2 + p.c) / (2 * √p.K) * (b.w + e + 2 * (1 - ze e / conj (ze e)).arg) +
      p.circular.strength p.K * b.w - chi p.K * (b.w + π / 2) := by
    have e5 : th0 (wn b e l M c).toOpening = b.w + e := by rw [th0, ep]; rfl
    have e6 : ∑ i, b.ρ i * b.offset i = 0 := Finset.sum_eq_zero fun i _ => by rw [eo i, mul_zero]
    have e7 : ∑ i, b.ρ i = p.c := h.tot
    unfold calC
    rw [e5, e3]
    show p.C + (π + (∑ i, b.ρ i * b.offset i) / 2) / √p.K - (2 + ∑ i, b.ρ i) / _ * _ + _ - _ + _ = _
    rw [e6, e7]
    simp only [zero_div, add_zero, mul_zero]
    rfl
  show tmF p e l M c b.w w = _
  rw [cH, e4, harm_full g.z_pos g.ordered g.marks p.K p.C hwi, ec, e3]
  have e8 : (cF g p.K (-p.b)).f w = ((wn default e l M c).cut (p.circular.strength p.K) (-p.b)).f w := by
    unfold cF; rw [e3]; rfl
  rw [e8]
  unfold tmF
  show _ = lHarm p.K (wn b e l M c).a.ρ (Rt (wn b e l M c).toOpening) (wn b e l M c).location w + _ - (lHarm p.K (wn b e l M c).a.ρ (Rt (wn b e l M c).toOpening) (wn b e l M c).location w + _ * (poleLog (conj (ze e)) w).im +
    chi p.K * (b.w + π / 2 - 2 * (poleLog (conj (ze e)) w).im) - _ * b.w + _)
  ring

/-! ### The relation of one window -/

/-- `Acn.Rl` without the point `y`. -/
def Rc (p : ConeProfile) (e : ℝ) (l : List ℂ) (M c : ℝ) (F : Sph → Sph) (q : CircleWord × DiskPair) : Prop :=
  Gd q.1 q.2.1 ∧ (Cf p e l M c q).trace ⊆ closure half ∧ ∀ t ∈ Tm, Disjoint (Af t q).trace (Ke e l M c) → (Af t q).Prefix ((Cf p e l M c q).map F)

theorem rc_null (he : e ∈ Ioo 0 (2 * π)) {F : Sph → Sph} (hF : Continuous F) {m : Measure (CircleWord × DiskPair)} (h : ∀ᵐ q ∂m, Gd q.1 q.2.1) :
    NullMeasurableSet {q | Rc p e l M c F q} m := by
  have mC := cf_meas (p := p) (l := l) (M := M) (c := c) he
  have h1 : MeasurableSet {q : CircleWord × DiskPair | (Cf p e l M c q).trace ⊆ closure half} := mC half_meas
  have h3 : ∀ t ∈ Tm, NullMeasurableSet {q | Disjoint (Af t q).trace (Ke e l M c) → (Af t q).Prefix ((Cf p e l M c q).map F)} m := fun t _ => by
    have hA := af_meas h t
    have a1 : NullMeasurableSet {q | Disjoint (Af t q).trace (Ke e l M c)} m := hA.nullMeasurableSet_preimage (N4_1.measurableSet_disjoint_trace ke_compact)
    have a2 : NullMeasurableSet {q | (Af t q).Prefix ((Cf p e l M c q).map F)} m :=
      (hA.prodMk ((N61_1.measurable_cmap hF).comp mC).aemeasurable).nullMeasurableSet_preimage N64_3Fin.measurableSet_prefix
    have e1 : {q | Disjoint (Af t q).trace (Ke e l M c) → (Af t q).Prefix ((Cf p e l M c q).map F)} =
        {q | Disjoint (Af t q).trace (Ke e l M c)}ᶜ ∪ {q | (Af t q).Prefix ((Cf p e l M c q).map F)} := by
      ext q; exact imp_iff_not_or
    rw [e1]; exact a1.compl.union a2
  have e2 : {q | Rc p e l M c F q} = {q | Gd q.1 q.2.1} ∩ ({q | (Cf p e l M c q).trace ⊆ closure half} ∩
      ⋂ t ∈ Tm, {q | Disjoint (Af t q).trace (Ke e l M c) → (Af t q).Prefix ((Cf p e l M c q).map F)}) := by
    ext q; simp only [Rc, mem_inter_iff, mem_ofPred_eq, mem_iInter]
  rw [e2]
  exact gd_meas.nullMeasurableSet.inter (h1.nullMeasurableSet.inter (NullMeasurableSet.biInter tm_count h3))

/-- **For each word.** (ADAPTED COPY of `Acn.rl_fib`.) -/
theorem rc_fib (hp : Fit p) (he : e ∈ Ioo 0 (2 * π)) (h : Wf p e b) (hw : Pw (ze e) l M c) {F : Sph → Sph} (hF : Continuous F)
    (hFe : ∀ q ∈ closure half, F q = chS (opb b0 e) q) :
    (diskK p.K (-p.b) p.C b).map (fun r => mpF p e l M c (b, r.2)) ≪ (opb b e).word.field p.K ∧ ∀ᵐ r ∂diskK p.K (-p.b) p.C b, Rc p e l M c F (b, r) := by
  have hK : 4 < p.K := hp.1.1
  have hK0 : 0 < p.K := by linarith
  have g := h.geo he hw
  have hl : (opb b e).word.legal := h.wlegal he
  obtain ⟨h1, h2⟩ := follow_wide (b := -p.b) (C := p.C) hK0 g h.legal hl
  have e1 : (fun r : DiskPair => mpF p e l M c (b, r.2)) = fun r => XF g p.K (-p.b) p.C r.2 := funext fun r => cmpF_eq he h g r.2
  have hac : (diskK p.K (-p.b) p.C b).map (fun r => mpF p e l M c (b, r.2)) ≪ (opb b e).word.field p.K := by rw [e1]; exact h1
  refine ⟨hac, ?_⟩
  have mm : Measurable fun r : DiskPair => mpF p e l M c (b, r.2) := (mpF_meas he).comp (measurable_const.prodMk measurable_snd)
  have a1 := N63_3Fin.graph_ae hK0 hl half_meas ((N72_2Fin.Leg.chordal_sites hK hl).mono fun c h => h.1)
  have k2 := ae_of_ae_map mm.aemeasurable (hac.ae_le a1)
  filter_upwards [gd_ae hK0 h.legal, k2, h2] with r r1 r2 r3
  obtain ⟨w1, w2, w3⟩ := gd_good r1
  refine ⟨r1, r2, fun t _ hd => ?_⟩
  obtain ⟨r, d⟩ := r
  refine (turn_iff w1 he hF hFe t d r2).2 ?_
  obtain ⟨τ, hτ, h5⟩ := r3.2 t (le_time g r3.1 ((ke_iff w1 t d).1 hd))
  refine ⟨τ, hτ, h5.trans ?_⟩
  show _ = ((crd p.K (opb b e).word (mpF p e l M c (b, d))).part 0 τ).map _
  rw [cmpF_eq he h g d]
  rfl

/-! ### From rational times to the time `s` -/

/-- (ADAPTED COPY of `Acn.sees_of`.) `dum` is the dummy word with the same tip. -/
theorem csees {K : ℝ} (hp : Fit p) (h0 : 0 < ρ) (h : CFar p A ρ e b) (hr : N47_2Fin.Whole r) (hA : N23_1Fin.AllGen r.W) (hw : r.W 0 = b.w) {s : ℝ≥0}
    (hl : ∀ s' < s, cis A ∈ closure (r.dom s')) (hno : ∀ s' < s, cis A ∉ r.trace s')
    (hz : cis (b.w + e) ∈ closure (r.dom s) \ r.trace s) {g : HField} (hC : (crd K (opb b e).word g).trace ⊆ closure half)
    {S : Set ℝ≥0} (hS : Dense S) (h0S : 0 ∈ S)
    (hq : ∀ t ∈ S, t ≤ s → ∃ τ ∈ Icc (0 : ℝ) 1, r.arc t = ((crd K (opb b e).word g).part 0 τ).map (chS (opb b e))) : Sees K A e b r s g := by
  have hD := dum_far hp h0 h
  set C := crd K (opb b e).word g with hCd
  have hF : ContinuousOn (chS (opb b e)) (closure half) := chS_cont (ze_im (h.ioo h0))
  have ht : ∀ a ∈ Icc (0 : ℝ) 1, (C.part 0 a).trace ⊆ closure half := fun a ha => (N72_2Fin.Leg.trace_mono ⟨a, ha, rfl⟩).trans hC
  rcases (zero_le : 0 ≤ s).eq_or_lt with h1 | h1
  · subst h1
    obtain ⟨τ, hτ, he⟩ := hq 0 h0S le_rfl
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_, fun t ht => absurd ht.1 (not_le.2 ht.2)⟩
    have h2 : chS (opb b e) (C.run 0) ∈ (r.arc 0).trace := by
      rw [he, tr_map (ht τ hτ) hF, N15_1.trace_part C le_rfl hτ.1 hτ.2]
      exact ⟨_, ⟨0, ⟨le_rfl, hτ.1⟩, rfl⟩, rfl⟩
    have h3 : pt (r.tip 0) = chS (opb b e) (C.run 0) := by
      rw [hr.arc_trace] at h2
      obtain ⟨_, ⟨v, hv, rfl⟩, h4⟩ := h2
      rw [← h4, le_antisymm hv.2 hv.1]
    rw [arc_zero, N7_3Fin.part_same, const_cmap, h3]
  obtain ⟨u, hu, hul⟩ : ∃ u : ℕ → ℝ≥0, (∀ n, u n ∈ Ioo 0 s ∧ u n ∈ S) ∧ Tendsto u atTop (𝓝 s) := by
    obtain ⟨v, -, hv, hvl⟩ := exists_seq_strictMono_tendsto' h1
    choose u hu1 hu2 using fun n => hS.exists_between (hv n).2
    exact ⟨u, fun n => ⟨⟨(hv n).1.trans (hu2 n).1, (hu2 n).2⟩, hu1 n⟩, tendsto_of_tendsto_of_tendsto_of_le_of_le hvl tendsto_const_nhds (fun n => (hu2 n).1.le) fun n => (hu2 n).2.le⟩
  obtain ⟨σ, hσ, e1, e2⟩ := lim_prefix hr h1 (fun n => (hu n).1.2.le) hul hC hF fun n => hq _ (hu n).2 (hu n).1.2.le
  refine ⟨σ, hσ, e1, fun t ht' => ?_⟩
  obtain ⟨n, hn⟩ := e2 t ht'
  have hun : u n < s := (hu n).1.2
  obtain ⟨s1, s2, s3⟩ := sins hp h0 h
  refine ⟨fun hq => ?_, fun v hv => ?_⟩
  · rw [hq] at hn
    obtain ⟨x, hx, hxe⟩ := hn
    have : x = cis (b.w + e) := (OnePoint.coe_injective hxe).trans (pole_opb b e)
    exact hz.2 (tr_mono hun.le (this ▸ hx))
  · by_contra hlt
    rw [not_lt] at hlt
    have g1 := h.wd.gap
    have g2 := h.lo
    have g3 := h.hi
    obtain ⟨θ, hθ, hθe⟩ : ∃ θ ∈ Ico A (b.w + e), px θ e b.w = v := by
      rcases hlt.eq_or_lt with h5 | h5
      · exact ⟨A, ⟨le_rfl, by linarith⟩, h5⟩
      · obtain ⟨θ, hθ, h6⟩ := beyond_px h0 hD (e := e) (b := dum p A ρ b) h5
        exact ⟨θ, ⟨hθ.1.le, hθ.2⟩, h6⟩
    have h4 : Real.sin ((b.w + e - θ) / 2) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.2]) (by linarith [hθ.1])).ne'
    rw [hv] at hn
    obtain ⟨x, hx, hxe⟩ := hn
    have h5 : x = cis θ := by
      have : pt x = pt ((opb b e).f (v : ℝ)) := hxe
      rw [OnePoint.coe_injective this, ← hθe, f_px h4 s3.ne']
    exact arc_miss hA (t := u n) (y := A) (z := b.w + e) ⟨by rw [hw]; linarith, by rw [hw]; linarith⟩ ⟨by rw [hw]; linarith, by rw [hw]; linarith⟩ ⟨hθ.1, hθ.2.le⟩
      ⟨hl _ hun, hno _ hun⟩ ⟨closure_mono (dom_anti hr hun.le) hz.1, fun h6 => hz.2 (tr_mono hun.le h6)⟩ (h5 ▸ hx)

/-! ### The windows -/

/-- What the windows give for the word `b` and the pair `x`. -/
def Win (p : ConeProfile) (e : ℕ → ℝ) (Φ : ℕ → CircleWord × DiskField → HField) (V : ℕ → Set CircleWord) (b : CircleWord) (x : DiskPair) : Prop :=
  ∀ A ρ : ℝ, 0 < ρ → ρ < 1 → CWd p A ρ b → ∀ s, Live x.1 b.w A ρ s → (∀ s' < s, cis A ∉ x.1.trace s') →
    ∃ n, b ∈ V n ∧ CFar p A ρ (e n) b ∧ Sees p.K A (e n) b x.1 s (Φ n (b, x.2)) ∧ FldAt p A ρ (e n) b x.2 (Φ n (b, x.2))

/-- **The windows serve all targets.** (Model: `Acn.winStep`.) -/
theorem win_all (hp : Fit p) : ∃ (e : ℕ → ℝ) (Φ : ℕ → CircleWord × DiskField → HField) (V : ℕ → Set CircleWord), (∀ n, Measurable (Φ n)) ∧ (∀ n, MeasurableSet (V n)) ∧
    (∀ n, ∀ b ∈ V n, (opb b (e n)).word.legal ∧ (diskK p.K (-p.b) p.C b).map (fun r => Φ n (b, r.2)) ≪ (opb b (e n)).word.field p.K) ∧
    ∀ (Ω X : Type) [MeasurableSpace Ω] [MeasurableSpace X] (ν : Measure Ω) (F : Ω → X) (G : Ω → DiskPair) (β : X → CircleWord), IsProbabilityMeasure ν → Measurable β →
      Given ν F G (fun z => diskK p.K (-p.b) p.C (β z)) → ∀ᵐ x ∂ν, Win p e Φ V (β (F x)) (G x) := by
  have hK : 0 < p.K := by linarith [hp.1.1]
  obtain ⟨u, hu⟩ := exists_surjective_nat Cd
  set Φ : Cd → CircleWord × DiskField → HField := fun i => if Ok i then mpF p i.1 (lc i.2.1) i.2.2.1 i.2.2.2 else fun _ => 0 with hΦ
  set V : Cd → Set CircleWord := fun i => {b | Ok i ∧ Wf p i.1 b} with hV
  have e1 : ∀ i, Ok i → Φ i = mpF p i.1 (lc i.2.1) i.2.2.1 i.2.2.2 := fun i hi => ite_eq_left hi
  have mV : ∀ i, MeasurableSet (V i) := fun i => (MeasurableSet.const _).inter (wf_mset p i.1)
  refine ⟨fun n => (u n).1, fun n => Φ (u n), fun n => V (u n), fun n => ?_, fun n => mV _, fun n b hb => ?_, ?_⟩
  · by_cases hi : Ok (u n)
    · show Measurable (Φ (u n)); rw [e1 _ hi]; exact mpF_meas hi.1
    · show Measurable (Φ (u n)); rw [hΦ]; simp only [ite_eq_right hi]; exact measurable_const
  · obtain ⟨F, hF, hFe⟩ := exists_mb hb.1.1
    refine ⟨hb.2.wlegal hb.1.1, ?_⟩
    show (diskK p.K (-p.b) p.C b).map (fun r => Φ (u n) (b, r.2)) ≪ _
    rw [e1 _ hb.1]
    exact (rc_fib hp hb.1.1 hb.2 hb.1.2 hF hFe).1
  intro Ω X _ _ ν F G β hP mβ hG
  have a1 : ∀ᵐ x ∂ν, β (F x) ∈ {b : CircleWord | b.legal} → (β (F x), G x) ∈ {q : CircleWord × DiskPair | Gd q.1 q.2.1} :=
    rnd hK mβ hG legal_meas (fun _ h => h) (fun m _ => gd_meas.nullMeasurableSet) fun b hb => gd_ae hK hb
  have a2 : ∀ᵐ x ∂ν, ∀ i : Cd, β (F x) ∈ V i → ∃ H : Sph → Sph, Continuous H ∧ (∀ q ∈ closure half, H q = chS (opb b0 i.1) q) ∧
      Rc p i.1 (lc i.2.1) i.2.2.1 i.2.2.2 H (β (F x), G x) := by
    refine ae_all_iff.2 fun i => ?_
    by_cases hi : Ok i
    · obtain ⟨H, hH, hHe⟩ := exists_mb hi.1
      filter_upwards [rnd hK mβ hG (mV i) (fun b hb => hb.2.legal) (Q := {q | Rc p i.1 (lc i.2.1) i.2.2.1 i.2.2.2 H q}) (fun m hm => rc_null hi.1 hH hm)
        fun b hb => (rc_fib hp hi.1 hb.2 hi.2 hH hHe).2] with x hx hb
      exact ⟨H, hH, hHe, hx hb⟩
    · exact Eventually.of_forall fun x hx => absurd hx.1 hi
  filter_upwards [a1, a2] with x k1 k2 A ρ h0 h1 hb s hl hno
  obtain ⟨w1, w2, w3⟩ := gd_good (k1 hb.legal)
  have hd0 : CFar p A ρ ((A + ρ - (β (F x)).w + 2 * π) / 2) (β (F x)) := ⟨hb, by linarith [hb.tip], by linarith [hb.tip]⟩
  obtain ⟨e, l, M, c, hlQ, hFar, hPw, hin, hcl⟩ := cover_live h0 w1 (dum_far hp h0 hd0).wd hl (TopologicalSpace.denseRange_denseSeq ℂ)
  have hC : CFar p A ρ e (β (F x)) := ⟨hb, hFar.lo, hFar.hi⟩
  obtain ⟨k, rfl⟩ := lc_surj l hlQ
  obtain ⟨n, hn⟩ := hu (e, k, M, c)
  have hi : Ok (u n) := by rw [hn]; exact ⟨hFar.ioo h0, hPw⟩
  have hm : β (F x) ∈ V (u n) := ⟨hi, by rw [hn]; exact hC.wf h0⟩
  have g := hFar.geo h0 hPw
  have e3 : ((u n).1 : ℝ) = e := by rw [hn]
  have e2 : Φ (u n) (β (F x), (G x).2) = mpF p e (lc k) M c (β (F x), (G x).2) := by rw [e1 _ hi, hn]
  refine ⟨n, hm, by show CFar p A ρ ((u n).1 : ℝ) _; rw [e3]; exact hC, ?_, ?_⟩
  · obtain ⟨H, hH, hHe, r1, r2, r4⟩ := k2 _ hm
    rw [hn] at hHe r2 r4
    show Sees p.K A ((u n).1 : ℝ) (β (F x)) (G x).1 s (Φ (u n) (β (F x), (G x).2))
    rw [e2, e3]
    refine csees hp h0 hC w1 w2 w3 hl.1 hno hcl r2 tm_dense tm_zero fun t ht hts => ?_
    refine (turn_iff w1 (hFar.ioo h0) hH hHe t (G x).2 r2).1 (r4 t ht ((ke_iff w1 t (G x).2).2 fun v hv => ?_))
    have hv' : v ∈ (G x).1.trace s := image_mono (Icc_subset_Icc_right hts) hv
    refine ⟨fun h => ?_, hin v (Or.inl hv')⟩
    rw [pole_opb] at h
    exact hcl.2 (h ▸ hv')
  · show FldAt p A ρ ((u n).1 : ℝ) (β (F x)) (G x).2 (Φ (u n) (β (F x), (G x).2))
    rw [e2, e3]
    have h5 := fldAt_of h0 h1 hFar g (fun v hv => by
      obtain ⟨q1, q2⟩ := hin v (Or.inr hv)
      exact ⟨by linarith [hPw.M_pos], by linarith [hPw.c_pos]⟩) (G x).2
    rw [← mpF_eq h0 hFar g] at h5
    exact h5

end IGBlueprint.Lib.N72_7Fin.Ccc
