import IGBlueprint.Lib.N77_4FinChtMap
import Mathlib.Topology.Separation.Lemmas

/-!
# Node 77.4, chart: the map on the closed strip

From `Raw` to `StubChart`: extension by limits, the two sides are the two frontiers (compactness of a period), and
no point has a segment of a side as preimage (`no_const`, from `StepLight`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open scoped Real

namespace IGBlueprint.Lib.N77_4Cht

open IGBlueprint.Lib.SphereTopology (continuous_invert invert_invert)
open IGBlueprint.Lib.SphereRiemann (pt_injective pt_ne_pole continuousAt_value)

variable {K L : Region} {m : ℝ} {Φ : ℂ → Sph}

theorem closure_strip (hm : 0 < m) : closure (openStrip m) = closedStrip m := by
  have := Complex.isOpenMap_re.preimage_closure_eq_closure_preimage Complex.continuous_re (Ioo 0 m)
  rw [closure_Ioo hm.ne] at this
  exact this.symm

theorem closed_cases {z : ℂ} (hz : z ∈ closedStrip m) : z.re = 0 ∨ z ∈ openStrip m ∨ z.re = m := by
  rcases hz.1.eq_or_lt with h | h
  · exact Or.inl h.symm
  rcases hz.2.eq_or_lt with h' | h'
  · exact Or.inr (Or.inr h')
  · exact Or.inr (Or.inl ⟨h, h'⟩)

/-- What the extension satisfies. -/
structure Ext (m : ℝ) (Φ φ : ℂ → Sph) : Prop where
  cont : ContinuousOn φ (closedStrip m)
  per : Periodic φ period
  eq : ∀ z ∈ openStrip m, φ z = Φ z

theorem exists_ext (R : Raw K L m Φ) : ∃ φ : ℂ → Sph, Ext m Φ φ := by
  have hcl := closure_strip R.pos
  set φ₀ := extendFrom (openStrip m) Φ with hφ₀
  have hc : ContinuousOn φ₀ (closedStrip m) := continuousOn_extendFrom hcl.ge fun x hx => by
    rcases closed_cases hx with h | h | h
    · exact R.limL x h
    · exact ⟨Φ x, R.cont x h⟩
    · exact R.limR x h
  have he : ∀ z ∈ openStrip m, φ₀ z = Φ z := extendFrom_extends R.cont
  have hP : ∀ z, z + period ∈ closedStrip m ↔ z ∈ closedStrip m := fun z => by
    show (z + period).re ∈ Icc 0 m ↔ z.re ∈ Icc 0 m
    rw [Complex.add_re, period_re, add_zero]
  have hso : openStrip m ⊆ closedStrip m := fun z hz => ⟨hz.1.le, hz.2.le⟩
  have hp : EqOn (fun z => φ₀ (z + period)) φ₀ (closedStrip m) := by
    refine EqOn.of_subset_closure (s := openStrip m) (fun z hz => ?_)
      (hc.comp (by fun_prop) fun z hz => (hP z).2 hz) hc hso hcl.ge
    show φ₀ (z + period) = φ₀ z
    rw [he _ (period_strip hz), he z hz, R.per z hz]
  classical
  refine ⟨fun z => if z ∈ closedStrip m then φ₀ z else pole, hc.congr fun z hz => by simp [hz], fun z => ?_,
    fun z hz => by simp [hso hz, he z hz]⟩
  by_cases hz : z ∈ closedStrip m
  · simp only [(hP z).2 hz, hz, ↓reduceIte]; exact hp hz
  · have : z + period ∉ closedStrip m := fun h => hz ((hP z).1 h)
    simp only [this, hz, ↓reduceIte]

variable {φ : ℂ → Sph}

theorem Ext.closure (R : Raw K L m Φ) (E : Ext m Φ φ) {z : ℂ} (hz : z ∈ closedStrip m) : φ z ∈ closure (K ∪ L)ᶜ := by
  have h1 : z ∈ _root_.closure (openStrip m) := (closure_strip R.pos).ge hz
  have h2 := ((E.cont z hz).mono (fun w hw => ⟨hw.1.le, hw.2.le⟩ : openStrip m ⊆ closedStrip m)).mem_closure_image h1
  rw [← R.onto]
  exact closure_mono (by rintro _ ⟨w, hw, rfl⟩; exact ⟨w, hw, (E.eq w hw).symm⟩) h2

/-- A side point goes into the set whose complement is left. -/
theorem Ext.side (R : Raw K L m Φ) (E : Ext m Φ φ) {F : Region} (hF : IsClosed F) {x : ℂ} (hx : x ∈ closedStrip m)
    (hp : ∀ N : Region, IsCompact N → N ⊆ Fᶜ → ∀ᶠ z in 𝓝[openStrip m] x, Φ z ∉ N) : φ x ∈ F := by
  by_contra hcon
  obtain ⟨N, hN, hNF, hNc⟩ := local_compact_nhds (hF.isOpen_compl.mem_nhds hcon)
  have : (𝓝[openStrip m] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 ((closure_strip R.pos).ge hx)
  have h1 : Tendsto φ (𝓝[openStrip m] x) (𝓝 (φ x)) :=
    (E.cont x hx).mono (fun w hw => ⟨hw.1.le, hw.2.le⟩ : openStrip m ⊆ closedStrip m)
  obtain ⟨z, ⟨hz1, hz2⟩, hz3⟩ := ((h1.eventually hN).and (hp N hNc hNF) |>.and self_mem_nhdsWithin).exists
  exact hz2 (E.eq z hz3 ▸ hz1)

theorem Ext.inK (h : Fills K L) (R : Raw K L m Φ) (E : Ext m Φ φ) {x : ℂ} (hx : x.re = 0) : φ x ∈ K := by
  refine E.side R h.clK ⟨hx.ge, by rw [hx]; exact R.pos.le⟩ fun N hN hNK => ?_
  obtain ⟨δ, hδ, h1⟩ := R.propL N hN hNK
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Complex.continuous_re.continuousAt.eventually (gt_mem_nhds (by rw [hx]; exact hδ)))] with z hz hzδ
  exact h1 z hz hzδ

theorem Ext.inL (h : Fills K L) (R : Raw K L m Φ) (E : Ext m Φ φ) {x : ℂ} (hx : x.re = m) : φ x ∈ L := by
  refine E.side R h.clL ⟨by rw [hx]; exact R.pos.le, hx.le⟩ fun N hN hNK => ?_
  obtain ⟨δ, hδ, h1⟩ := R.propR N hN hNK
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Complex.continuous_re.continuousAt.eventually (lt_mem_nhds (by rw [hx]; exact sub_lt_self m hδ)))] with z hz hzδ
  exact h1 z hz hzδ

theorem Ext.inO (R : Raw K L m Φ) (E : Ext m Φ φ) {x : ℂ} (hx : x ∈ openStrip m) : φ x ∈ (K ∪ L)ᶜ := by
  rw [E.eq x hx, ← R.onto]; exact ⟨x, hx, rfl⟩

/-- The closed strip covers the closure of the region. -/
theorem Ext.cover (R : Raw K L m Φ) (E : Ext m Φ φ) : _root_.closure (K ∪ L)ᶜ ⊆ φ '' closedStrip m := by
  set Q : Set ℂ := Icc 0 m ×ℂ Icc 0 (2 * π) with hQ
  have hQs : Q ⊆ closedStrip m := fun z hz => hz.1
  have hQc : IsCompact (φ '' Q) := (isCompact_Icc.reProdIm isCompact_Icc).image_of_continuousOn (E.cont.mono hQs)
  refine (closure_minimal ?_ hQc.isClosed).trans (image_mono hQs)
  rw [← R.onto]
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨k, hk⟩ := exists_im z
  refine ⟨z + k * period, ⟨?_, hk⟩, ?_⟩
  · show (z + k * period).re ∈ Icc 0 m
    rw [add_int_re]; exact ⟨hz.1.le, hz.2.le⟩
  · rw [← E.eq z hz]; exact E.per.int_mul k z

theorem Ext.left (h : Fills K L) (R : Raw K L m Φ) (E : Ext m Φ φ) : φ '' {z | z.re = 0} = frontier K := by
  rw [frontier_eq_closure_inter_closure, h.clK.closure_eq]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx : x.re = 0 := hx
    exact ⟨E.inK h R hx, closure_mono (compl_subset_compl.2 subset_union_left)
      (E.closure R ⟨hx.ge, by rw [hx]; exact R.pos.le⟩)⟩
  · rintro ⟨hyK, hy⟩
    have h1 : y ∈ _root_.closure (K ∪ L)ᶜ := by
      rw [compl_union]
      have := h.clL.isOpen_compl.inter_closure (t := Kᶜ) ⟨fun hL => h.dis.le_bot ⟨hyK, hL⟩, hy⟩
      rwa [inter_comm]
    obtain ⟨z, hz, rfl⟩ := E.cover R h1
    rcases closed_cases hz with hz | hz | hz
    · exact ⟨z, hz, rfl⟩
    · exact (E.inO R hz (Or.inl hyK)).elim
    · exact (h.dis.le_bot ⟨hyK, E.inL h R hz⟩).elim

theorem Ext.right (h : Fills K L) (R : Raw K L m Φ) (E : Ext m Φ φ) : φ '' {z | z.re = m} = frontier L := by
  rw [frontier_eq_closure_inter_closure, h.clL.closure_eq]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx : x.re = m := hx
    exact ⟨E.inL h R hx, closure_mono (compl_subset_compl.2 subset_union_right)
      (E.closure R ⟨by rw [hx]; exact R.pos.le, hx.le⟩)⟩
  · rintro ⟨hyL, hy⟩
    have h1 : y ∈ _root_.closure (K ∪ L)ᶜ := by
      rw [compl_union]
      exact h.clK.isOpen_compl.inter_closure (t := Lᶜ) ⟨fun hK => h.dis.le_bot ⟨hK, hyL⟩, hy⟩
    obtain ⟨z, hz, rfl⟩ := E.cover R h1
    rcases closed_cases hz with hz | hz | hz
    · exact (h.dis.le_bot ⟨E.inK h R hz, hyL⟩).elim
    · exact (E.inO R hz (Or.inr hyL)).elim
    · exact ⟨z, hz, rfl⟩

/-- **No segment of a side goes to one point**, read in a coordinate `q` of the sphere without `bad`. -/
theorem no_const (R : Raw K L m Φ) (E : Ext m Φ φ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {x : ℂ} (hx : x ∈ closedStrip m)
    (hs : halfDisk σ x m ⊆ openStrip m) (hc : {z | z ∈ ball x m ∧ 0 ≤ σ * (z.re - x.re)} ⊆ closedStrip m)
    {q : Sph → ℂ} {bad : Sph} (hq : ∀ y, y ≠ bad → ContinuousAt q y) (hi : ∀ y y', y ≠ bad → y' ≠ bad → q y = q y' → y = y')
    (hd : ∀ z ∈ openStrip m, DifferentiableAt ℂ (fun w => q (Φ w)) z) (hb : φ x ≠ bad) {ε : ℝ} (hε : 0 < ε)
    (hseg : ∀ z ∈ ball x ε, z.re = x.re → φ z = φ x) : False := by
  have hm := R.pos
  have h1 : ∀ᶠ z in 𝓝[closedStrip m] x, φ z ≠ bad := (E.cont x hx).eventually (isOpen_ne.mem_nhds hb)
  obtain ⟨ρ, hρ, hρb⟩ := Metric.mem_nhdsWithin_iff.1 h1
  set r := min m (min ε ρ) with hr
  have hr0 : 0 < r := lt_min hm (lt_min hε hρ)
  have hrm : r ≤ m := min_le_left _ _
  have hrε : r ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
  have hrρ : r ≤ ρ := (min_le_right _ _).trans (min_le_right _ _)
  have hs' : halfDisk σ x r ⊆ openStrip m := fun z hz => hs ⟨ball_subset_ball hrm hz.1, hz.2⟩
  have hc' : {z | z ∈ ball x r ∧ 0 ≤ σ * (z.re - x.re)} ⊆ closedStrip m := fun z hz => hc ⟨ball_subset_ball hrm hz.1, hz.2⟩
  have hnb : ∀ z ∈ {z | z ∈ ball x r ∧ 0 ≤ σ * (z.re - x.re)}, φ z ≠ bad := fun z hz =>
    hρb ⟨ball_subset_ball hrρ hz.1, hc' hz⟩
  have key := stepLight σ x r (fun z => q (φ z)) (q (φ x)) hσ hr0
    (fun z hz => ((hd z (hs' hz)).congr_of_eventuallyEq (by
      filter_upwards [(isOpen_strip m).mem_nhds (hs' hz)] with w hw
      simp only [E.eq w hw])).differentiableWithinAt)
    (fun z hz => (hq _ (hnb z hz)).comp_continuousWithinAt ((E.cont z (hc' hz)).mono hc'))
    (fun z hz hre => by simp only [hseg z (ball_subset_ball hrε hz) hre])
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσa : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  have hpt : ∀ t : ℝ, 0 < t → t < r → x + ((σ * t : ℝ) : ℂ) ∈ halfDisk σ x r := fun t h0 ht => by
    refine ⟨?_, ?_⟩
    · rw [mem_ball_iff_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_mul, hσa, one_mul, abs_of_pos h0]
      exact ht
    · rw [Complex.add_re, Complex.ofReal_re, add_sub_cancel_left, ← mul_assoc, hσ2, one_mul]; exact h0
  have hval : ∀ z ∈ halfDisk σ x r, Φ z = φ x := fun z hz => by
    rw [← E.eq z (hs' hz)]
    exact hi _ _ (hnb z ⟨hz.1, hz.2.le⟩) hb (key z hz)
  have hz1 := hpt (r / 3) (by linarith) (by linarith)
  have hz2 := hpt (r / 2) (by linarith) (by linarith)
  obtain ⟨k, hk⟩ := R.deck _ (hs' hz1) _ (hs' hz2) ((hval _ hz1).trans (hval _ hz2).symm)
  have h3 := congrArg Complex.re hk
  rw [add_int_re] at h3
  simp only [Complex.add_re, Complex.ofReal_re] at h3
  have h4 : σ * (r / 2 - r / 3) = 0 := by linarith
  rcases mul_eq_zero.1 h4 with h5 | h5
  · rw [h5] at hσ2; simp at hσ2
  · linarith

theorem Ext.light (h : Fills K L) (R : Raw K L m Φ) (E : Ext m Φ φ) (p : Sph) :
    IsTotallyDisconnected (closedStrip m ∩ φ ⁻¹' {p}) := by
  intro t ht htc
  have hm := R.pos
  have hte : ∀ z ∈ t, φ z = p := fun z hz => (ht hz).2
  -- a line of a side is excluded
  have line : ∀ (σ c : ℝ), (σ = 1 ∨ σ = -1) → (∀ z ∈ t, z.re = c) → c ∈ Icc 0 m →
      (∀ x : ℂ, x.re = c → halfDisk σ x m ⊆ openStrip m ∧ {z | z ∈ ball x m ∧ 0 ≤ σ * (z.re - x.re)} ⊆ closedStrip m) →
      ∀ (q : Sph → ℂ) (bad : Sph), (∀ y, y ≠ bad → ContinuousAt q y) → (∀ y y', y ≠ bad → y' ≠ bad → q y = q y' → y = y') →
      (∀ z ∈ openStrip m, DifferentiableAt ℂ (fun w => q (Φ w)) z) → p ≠ bad → t.Subsingleton := by
    intro σ c hσ htl hcm hdisk q bad hq hi hd hpb
    have main : ∀ z ∈ t, ∀ w ∈ t, z.im < w.im → False := by
      intro z hz w hw hzw
      have hiv := htc.intermediate_value hz hw Complex.continuous_im.continuousOn
      have seg : ∀ v : ℂ, v.re = c → v.im ∈ Icc z.im w.im → φ v = p := by
        intro v hv1 hv2
        obtain ⟨s, hs, hsv⟩ := hiv hv2
        have : s = v := Complex.ext ((htl s hs).trans hv1.symm) hsv
        exact this ▸ hte s hs
      set x : ℂ := ⟨c, (z.im + w.im) / 2⟩ with hx
      have hxp : φ x = p := seg x rfl ⟨by show z.im ≤ (z.im + w.im) / 2; linarith, by show (z.im + w.im) / 2 ≤ w.im; linarith⟩
      obtain ⟨h1, h2⟩ := hdisk x rfl
      refine no_const R E hσ (x := x) hcm h1 h2 hq hi hd (by rw [hxp]; exact hpb) (ε := (w.im - z.im) / 2) (by linarith) ?_
      intro v hv hvr
      rw [hxp]
      have h3 := abs_lt.1 ((Complex.abs_im_le_norm (v - x)).trans_lt (mem_ball_iff_norm.1 hv))
      rw [Complex.sub_im, show x.im = (z.im + w.im) / 2 from rfl] at h3
      exact seg v hvr ⟨by linarith [h3.1], by linarith [h3.2]⟩
    intro z hz w hw
    refine Complex.ext ((htl z hz).trans (htl w hw).symm) ?_
    rcases lt_trichotomy z.im w.im with h1 | h1 | h1
    · exact (main z hz w hw h1).elim
    · exact h1
    · exact (main w hw z hz h1).elim
  have hno0 : ∀ z ∈ openStrip m, Φ z ≠ pt 0 := fun z hz h0 => E.inO R hz (Or.inl (by rw [E.eq z hz, h0]; exact h.zero))
  have hnop : ∀ z ∈ openStrip m, Φ z ≠ pole := fun z hz h0 => E.inO R hz (Or.inr (by rw [E.eq z hz, h0]; exact h.pole))
  by_cases hpK : p ∈ K
  · refine line 1 0 (Or.inl rfl) (fun z hz => ?_) ⟨le_rfl, hm.le⟩ (fun x hx => ⟨(left_disk hm hx).1, fun z hz => ?_⟩)
      value pole (fun y hy => ?_) (fun y y' hy hy' he => ?_) R.holo (fun hpp => h.dis.le_bot ⟨hpK, hpp ▸ h.pole⟩)
    · rcases closed_cases (ht hz).1 with h1 | h1 | h1
      · exact h1
      · exact (E.inO R h1 (Or.inl (hte z hz ▸ hpK))).elim
      · exact (h.dis.le_bot ⟨hte z hz ▸ hpK, E.inL h R h1⟩).elim
    · have h2 := (le_abs_self _).trans_lt ((Complex.abs_re_le_norm (z - x)).trans_lt (mem_ball_iff_norm.1 hz.1))
      have h3 := hz.2
      rw [Complex.sub_re, hx, sub_zero] at h2
      rw [hx] at h3
      exact ⟨by linarith, h2.le⟩
    · rw [← value_ne hy]; exact continuousAt_value _
    · rw [← value_ne hy, ← value_ne hy', he]
  by_cases hpL : p ∈ L
  · have hip : ∀ y : Sph, y ≠ pt 0 → invert y ≠ pole := fun y hy h0 => hy (by rw [← invert_invert y, h0]; rfl)
    refine line (-1) m (Or.inr rfl) (fun z hz => ?_) ⟨hm.le, le_rfl⟩ (fun x hx => ⟨(right_disk hm hx).1, fun z hz => ?_⟩)
      (fun y => value (invert y)) (pt 0) (fun y hy => ?_) (fun y y' hy hy' he => ?_) (fun z hz => ?_)
      (fun hpp => h.dis.le_bot ⟨h.zero, hpp ▸ hpL⟩)
    · rcases closed_cases (ht hz).1 with h1 | h1 | h1
      · exact (h.dis.le_bot ⟨E.inK h R h1, hte z hz ▸ hpL⟩).elim
      · exact (E.inO R h1 (Or.inr (hte z hz ▸ hpL))).elim
      · exact h1
    · have h2 := (abs_lt.1 ((Complex.abs_re_le_norm (z - x)).trans_lt (mem_ball_iff_norm.1 hz.1))).1
      have h3 := hz.2
      rw [Complex.sub_re, hx] at h2
      rw [hx] at h3
      exact ⟨by linarith, by linarith⟩
    · have h1 : ContinuousAt value (invert y) := by rw [← value_ne (hip y hy)]; exact continuousAt_value _
      exact ContinuousAt.comp (g := value) h1 continuous_invert.continuousAt
    · have h1 : invert y = invert y' := by
        rw [← value_ne (hip y hy), ← value_ne (hip y' hy')]; exact congrArg pt he
      rw [← invert_invert y, h1, invert_invert]
    · have hv0 : value (Φ z) ≠ 0 := fun h0 => hno0 z hz (by rw [← value_ne (hnop z hz), h0])
      refine ((R.holo z hz).inv hv0).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_strip m).mem_nhds hz] with w hw
      have hw0 : value (Φ w) ≠ 0 := fun h0 => hno0 w hw (by rw [← value_ne (hnop w hw), h0])
      have : invert (Φ w) = pt (value (Φ w))⁻¹ := by
        conv_lhs => rw [← value_ne (hnop w hw)]
        exact SphereTopology.invert_pt_of_ne hw0
      show value (invert (Φ w)) = _
      rw [this]; rfl
  · -- interior points have a countable preimage
    rcases t.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
    · exact subsingleton_empty
    have hopen : ∀ w ∈ t, w ∈ openStrip m := fun w hw => by
      rcases closed_cases (ht hw).1 with h1 | h1 | h1
      · exact (hpK (hte w hw ▸ E.inK h R h1)).elim
      · exact h1
      · exact (hpL (hte w hw ▸ E.inL h R h1)).elim
    have hsub : t ⊆ range fun k : ℤ => z + (k : ℂ) * period := fun w hw => by
      obtain ⟨k, hk⟩ := R.deck z (hopen z hz) w (hopen w hw) (by
        rw [← E.eq z (hopen z hz), ← E.eq w (hopen w hw), hte z hz, hte w hw])
      exact ⟨k, hk.symm⟩
    exact ((countable_range _).mono hsub).isTotallyDisconnected t subset_rfl htc

theorem stub_of_raw {A D : Curve} (h : Fills (innerFill A) (outerFill D)) (R : Raw (innerFill A) (outerFill D) m Φ) :
    ∃ φ : ℂ → Sph, StubChart A D m φ := by
  obtain ⟨φ, E⟩ := exists_ext R
  obtain ⟨Θ, h1, h2, h3⟩ := R.turn
  refine ⟨φ, R.pos, E.cont, E.per, ?_, ?_, E.left h R, E.right h R, E.light h R, ?_, Θ, h1, h2, ?_⟩
  · rw [← R.onto]; exact image_congr E.eq
  · intro z hz w hw he
    exact R.deck z hz w hw (by rw [← E.eq z hz, ← E.eq w hw, he])
  · intro z hz
    refine (R.holo z hz).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_strip m).mem_nhds hz] with w hw
    simp only [E.eq w hw]
  · intro z hz v hv
    exact h3 z hz v (by rw [← E.eq z hz]; exact hv)

end IGBlueprint.Lib.N77_4Cht
