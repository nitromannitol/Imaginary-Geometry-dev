import IGBlueprint.Lib.N36_3CutDefs
import IGBlueprint.Lib.N36_3CutCurve
import IGBlueprint.Lib.N36_3Order
import IGBlueprint.Lib.N4_1ClosedCurveMap
import IGBlueprint.Lib.N27_5BankMatch

/-!
# Node 36.3: excursions and completions across the cut

Once the branches of the restarted picture are the images of branches of a fresh picture, every late
excursion is the image of an excursion of the fresh picture, and completions are carried across.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N36_3

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N1_1

local notation "I" => unitInterval

/-! ### Traces -/

/-- The facts about a branch read in the half plane. -/
structure Trace (F : ℝ → Sph) : Prop where
  cont : Continuous F
  mem : ∀ x, F x ∈ closure half
  cap : ∀ c d, 0 ≤ c → 0 ≤ d → F '' Icc 0 d ⊆ F '' Icc 0 c → d ≤ c
  int : ∀ x y, 0 ≤ x → x < y → ∃ w ∈ Icc x y, F w ∈ half

/-- The branch of `r` read in the half plane from `u`. -/
def path (u : ℂ) (r : Radial) : ℝ → Sph := fun x => diskToHalf u (pt (r.tip x.toNNReal))

private theorem diskToHalf_mem_half {u : ℂ} (hu : u ∈ H) {x : ℂ} (hx : ‖x‖ < 1) :
    diskToHalf u (pt x) ∈ half := by
  have h1 : x ≠ 1 := by
    rintro rfl
    simp at hx
  change (if x = 1 then pole else pt ((u - x*star u)/(1-x))) ∈ half
  rw [if_neg h1]
  refine ⟨_, ?_, rfl⟩
  have hu' : 0 < u.im := hu
  have h2 : (1 : ℂ) - x ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  have e : ((u - x*star u)/(1-x)).im =
      u.im * (1 - Complex.normSq x) / Complex.normSq (1-x) := by
    rw [Complex.div_im, ← sub_div]
    congr 1
    simp [Complex.normSq_apply]
    ring
  change 0 < ((u - x*star u)/(1-x)).im
  rw [e]
  refine div_pos (mul_pos hu' (sub_pos.2 ?_)) (Complex.normSq_pos.2 h2)
  rw [Complex.normSq_eq_norm_sq]
  nlinarith [norm_nonneg x]

theorem path_trace {u : ℂ} (hu : u ∈ H) {r : Radial} (hl : r.life = ⊤) (hv : r.valid) :
    Trace (path u r) := by
  have hinj : Function.Injective fun v : ℂ => diskToHalf u (pt v) :=
    (N59_2.diskToHalf_injective hu).comp OnePoint.coe_injective
  have hcap : ∀ c d : ℝ, 0 ≤ c → 0 ≤ d →
      (∀ z ∈ r.tip '' Icc 0 d.toNNReal, z ∈ D → z ∈ r.tip '' Icc 0 c.toNNReal) → d ≤ c := by
    intro c d hc hd h
    have := time_le hl hv h
    exact (Real.toNNReal_le_toNNReal_iff hc).1 this
  have himg : ∀ c d : ℝ, 0 ≤ d → path u r '' Icc 0 d ⊆ path u r '' Icc 0 c →
      r.tip '' Icc 0 d.toNNReal ⊆ r.tip '' Icc 0 c.toNNReal := by
    intro c d hd h
    rintro _ ⟨τ, hτ, rfl⟩
    have h1 : (τ : ℝ) ∈ Icc 0 d := by
      refine ⟨τ.coe_nonneg, ?_⟩
      have := hτ.2
      rwa [← NNReal.coe_le_coe, Real.coe_toNNReal d hd] at this
    obtain ⟨y, hy, hye⟩ := h ⟨(τ : ℝ), h1, rfl⟩
    have := hinj hye
    rw [Real.toNNReal_coe] at this
    exact ⟨y.toNNReal, ⟨zero_le, Real.toNNReal_le_toNNReal hy.2⟩, this⟩
  refine ⟨(continuous_branch hu hl hv).comp continuous_real_toNNReal,
    fun x => diskToHalf_mem hu (norm_tip_le hl hv _), fun c d hc hd h => ?_, ?_⟩
  · exact hcap c d hc hd fun z hz _ => himg c d hd h hz
  · intro x y hx hxy
    by_contra hno
    push Not at hno
    refine (not_le.2 hxy) (hcap x y hx (hx.trans hxy.le) ?_)
    rintro _ ⟨τ, hτ, rfl⟩ hD
    have hy0 : 0 ≤ y := hx.trans hxy.le
    rcases le_or_gt τ x.toNNReal with h | h
    · exact ⟨τ, ⟨zero_le, h⟩, rfl⟩
    exfalso
    have h1 : (τ : ℝ) ∈ Icc x y := by
      constructor
      · exact (Real.toNNReal_lt_iff_lt_coe hx).1 h |>.le
      · have := hτ.2
        rwa [← NNReal.coe_le_coe, Real.coe_toNNReal y hy0] at this
    refine hno _ h1 ?_
    unfold path
    rw [Real.toNNReal_coe]
    exact diskToHalf_mem_half hu (by simpa [D] using hD)

namespace Trace

variable {F G : ℝ → Sph}

theorem noPause (hF : Trace F) {a b : ℝ} (ha : 0 ≤ a) : NoPause F a b := by
  intro x y hax hxy _ h
  have hx : 0 ≤ x := ha.trans hax
  refine (not_le.2 hxy) (hF.cap x y hx (hx.trans hxy.le) ?_)
  rintro _ ⟨w, hw, rfl⟩
  rcases le_or_gt w x with h1 | h1
  · exact ⟨w, ⟨hw.1, h1⟩, rfl⟩
  · exact ⟨x, ⟨hx, le_rfl⟩, (h w ⟨h1.le, hw.2⟩).symm⟩

theorem nontrivial (hF : Trace F) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    (seg F a b).Nontrivial := by
  change (seg F a b).trace.Nontrivial
  rw [seg_trace hF.cont hab.le]
  by_contra h
  refine hF.noPause ha a b le_rfl hab le_rfl fun z hz => ?_
  exact Set.not_nontrivial_iff.1 h ⟨z, hz, rfl⟩ ⟨a, left_mem_Icc.2 hab.le, rfl⟩

theorem zero_of_seg (hF : Trace F) (hG : Trace G) {d : ℝ} (hd : 0 ≤ d)
    (h : seg F 0 0 = seg G 0 d) : d = 0 := by
  have ht := congrArg Curve.trace h
  rw [seg_trace hF.cont le_rfl, seg_trace hG.cont hd, Icc_self, image_singleton] at ht
  have h0 : G 0 = F 0 := by
    have : G 0 ∈ G '' Icc 0 d := ⟨0, left_mem_Icc.2 hd, rfl⟩
    rwa [← ht] at this
  refine le_antisymm (hG.cap 0 d le_rfl hd ?_) hd
  rw [← ht, Icc_self, image_singleton, h0]

theorem le_of_prefix (hF : Trace F) {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : (seg F 0 c).Prefix (seg F 0 d)) : c ≤ d := by
  have := trace_prefix_subset h
  rw [seg_trace hF.cont hc, seg_trace hF.cont hd] at this
  exact hF.cap d c hd hc this

/-- Equal initial pieces of two branches, with the change of time between them. -/
theorem tc (hF : Trace F) (hG : Trace G) {c d : ℝ} (hc : 0 < c) (hd : 0 ≤ d)
    (h : seg F 0 c = seg G 0 d) : 0 < d ∧ TC F G 0 c 0 d := by
  have hd' : 0 < d := by
    rcases hd.lt_or_eq with h1 | h1
    · exact h1
    · rw [← h1] at h
      exact absurd (hG.zero_of_seg hF hc.le h.symm) hc.ne'
  exact ⟨hd', TC_of_seg_eq hF.cont hG.cont hc hd' (hF.noPause le_rfl) (hG.noPause le_rfl) h⟩

end Trace

/-- The change of time carries the end of a common initial piece to its end. -/
theorem theta_at {F G : ℝ → Sph} (hF : Trace F) (hG : Trace G) {s c c' : ℝ} {θ : ℝ → ℝ}
    (hθc : ContinuousOn θ (Icc 0 s)) (hθm : StrictMonoOn θ (Icc 0 s)) (h0 : θ 0 = 0)
    (he : EqOn F (G ∘ θ) (Icc 0 s)) (hc : 0 ≤ c) (hcs : c ≤ s) (hc' : 0 ≤ c')
    (h : seg F 0 c = seg G 0 c') : θ c = c' := by
  have hs : 0 ≤ s := hc.trans hcs
  have hsub : Icc 0 c ⊆ Icc 0 s := Icc_subset_Icc_right hcs
  have hθ0 : 0 ≤ θ c := by
    rw [← h0]
    exact hθm.monotoneOn (left_mem_Icc.2 hs) ⟨hc, hcs⟩ hc
  have himg : θ '' Icc 0 c = Icc 0 (θ c) := by
    rw [(hθc.mono hsub).image_Icc_of_monotoneOn hc (hθm.mono hsub).monotoneOn, h0]
  have e : G '' Icc 0 (θ c) = G '' Icc 0 c' := by
    have ht := congrArg Curve.trace h
    rw [seg_trace hF.cont hc, seg_trace hG.cont hc'] at ht
    rw [← himg, ← image_comp, ← ht]
    exact (he.mono hsub).image_eq.symm
  exact le_antisymm (hG.cap c' (θ c) hc' hθ0 e.subset) (hG.cap (θ c) c' hθ0 hc' e.symm.subset)

/-! ### Passing changes of time through `φ` -/

theorem TC_down {F F' G G' : ℝ → Sph} {φ : Sph → Sph} (hinj : InjOn φ half)
    (hbd : ∀ x ∈ closure half \ half, φ x ∉ φ '' half) (hG : Trace G) (hG' : Trace G')
    {s s' c d c' d' : ℝ} (hF : ∀ τ, 0 ≤ τ → F (s + τ) = φ (G τ))
    (hF' : ∀ τ, 0 ≤ τ → F' (s' + τ) = φ (G' τ)) (hc : 0 ≤ c) (hcd : c < d) (hc' : 0 ≤ c')
    (h : TC F F' (s + c) (s + d) (s' + c') (s' + d')) : TC G G' c d c' d' := by
  obtain ⟨θ, hθc, hθm, ha, hb, he⟩ := h
  have hmaps : MapsTo (fun τ => s + τ) (Icc c d) (Icc (s + c) (s + d)) :=
    fun τ hτ => ⟨add_le_add_right hτ.1 s, add_le_add_right hτ.2 s⟩
  let κ : ℝ → ℝ := fun τ => θ (s + τ) - s'
  have hκc : ContinuousOn κ (Icc c d) :=
    (hθc.comp (continuous_const.add continuous_id).continuousOn hmaps).sub continuousOn_const
  have hκm : StrictMonoOn κ (Icc c d) := fun x hx y hy hxy =>
    sub_lt_sub_right (hθm (hmaps hx) (hmaps hy) (add_lt_add_right hxy s)) s'
  have hκa : κ c = c' := by
    change θ (s + c) - s' = c'
    rw [ha, add_sub_cancel_left]
  have hκb : κ d = d' := by
    change θ (s + d) - s' = d'
    rw [hb, add_sub_cancel_left]
  refine ⟨κ, hκc, hκm, hκa, hκb, ?_⟩
  have hgood : EqOn G (G' ∘ κ) (Icc c d ∩ G ⁻¹' half) := by
    rintro τ ⟨hτ, hτh⟩
    have hτ0 : 0 ≤ τ := hc.trans hτ.1
    have hκ0 : 0 ≤ κ τ :=
      hc'.trans (hκa ▸ hκm.monotoneOn (left_mem_Icc.2 hcd.le) hτ hτ.1)
    have e1 : φ (G τ) = φ (G' (κ τ)) := by
      rw [← hF τ hτ0, ← hF' (κ τ) hκ0]
      have := he (hmaps hτ)
      rw [this, Function.comp_apply]
      congr 1
      change θ (s + τ) = s' + (θ (s + τ) - s')
      ring
    have h2 : G' (κ τ) ∈ half := by
      by_contra h2
      exact hbd _ ⟨hG'.mem _, h2⟩ ⟨G τ, hτh, e1⟩
    exact hinj hτh h2 e1
  have hopen : IsOpen half := isOpen_half
  have hdense : Icc c d ⊆ closure (Icc c d ∩ G ⁻¹' half) := by
    have hIoo : Ioo c d ⊆ closure (Icc c d ∩ G ⁻¹' half) := by
      intro x hx
      rw [Metric.mem_closure_iff]
      intro ε hε
      have hx0 : 0 ≤ x := hc.trans hx.1.le
      have hxy : x < min d (x + ε/2) := lt_min hx.2 (by linarith)
      obtain ⟨w, hw, hwh⟩ := hG.int x _ hx0 hxy
      have hwd : w ≤ d := hw.2.trans (min_le_left _ _)
      have hwe : w ≤ x + ε/2 := hw.2.trans (min_le_right _ _)
      refine ⟨w, ⟨⟨hx.1.le.trans hw.1, hwd⟩, hwh⟩, ?_⟩
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hw.1)]
      linarith
    have := closure_minimal hIoo isClosed_closure
    rwa [closure_Ioo hcd.ne] at this
  exact hgood.of_subset_closure hG.cont.continuousOn (hG'.cont.comp_continuousOn hκc)
    inter_subset_left hdense

theorem TC_up {F F' G G' : ℝ → Sph} {φ : Sph → Sph} {s s' c d c' d' : ℝ}
    (hF : ∀ τ, 0 ≤ τ → F (s + τ) = φ (G τ)) (hF' : ∀ τ, 0 ≤ τ → F' (s' + τ) = φ (G' τ))
    (hc : 0 ≤ c) (hcd : c ≤ d) (hc' : 0 ≤ c') (h : TC G G' c d c' d') :
    TC F F' (s + c) (s + d) (s' + c') (s' + d') := by
  obtain ⟨θ, hθc, hθm, ha, hb, he⟩ := h
  have hmaps : MapsTo (fun x => x - s) (Icc (s + c) (s + d)) (Icc c d) :=
    fun x hx => ⟨le_sub_iff_add_le'.2 hx.1, sub_le_iff_le_add'.2 hx.2⟩
  refine ⟨fun x => s' + θ (x - s), ?_, ?_, ?_, ?_, ?_⟩
  · exact continuousOn_const.add
      (hθc.comp (continuous_id.sub continuous_const).continuousOn hmaps)
  · exact fun x hx y hy hxy =>
      add_lt_add_right (hθm (hmaps hx) (hmaps hy) (sub_lt_sub_right hxy s)) s'
  · show s' + θ (s + c - s) = s' + c'
    rw [add_sub_cancel_left, ha]
  · show s' + θ (s + d - s) = s' + d'
    rw [add_sub_cancel_left, hb]
  · intro x hx
    have h1 := hmaps hx
    have h2 : 0 ≤ x - s := hc.trans h1.1
    have h3 : 0 ≤ θ (x - s) :=
      hc'.trans (ha ▸ hθm.monotoneOn (left_mem_Icc.2 hcd) h1 h1.1)
    have e1 := hF (x - s) h2
    rw [add_sub_cancel] at e1
    change F x = F' (s' + θ (x - s))
    rw [e1, hF' _ h3, he h1, Function.comp_apply]

/-! ### Curves under `φ` -/

theorem ofFun_eqOn {f g : ℝ → Sph} (h : ∀ u : I, f u = g u) :
    Curve.ofFun f = Curve.ofFun g := by
  unfold Curve.ofFun
  congr 1
  congr 1
  funext p
  exact propext (forall_congr' fun u => by rw [h u])

theorem run_cont (c : Curve) : Continuous c.run := by
  have e : c.run = fun t => c.rep (projIcc 0 1 zero_le_one t) := by
    funext t
    unfold Curve.run
    split_ifs with h h1
    · rw [projIcc_of_mem zero_le_one h]
    · rw [projIcc_of_le_left zero_le_one h1.le]
      rfl
    · have h2 : 1 ≤ t := by
        by_contra h2
        exact h ⟨not_lt.1 h1, (not_le.1 h2).le⟩
      rw [projIcc_of_right_le zero_le_one h2]
      rfl
  rw [e]
  exact c.rep.continuous.comp continuous_projIcc

theorem run_noPause {l : Curve} (hl : l.Nontrivial) : NoPause l.run 0 1 := by
  intro x y hx hxy hy h
  have hxI : x ∈ I := ⟨hx, hxy.le.trans hy⟩
  have hyI : y ∈ I := ⟨hx.trans hxy.le, hy⟩
  have hrun (t : I) : l.run t = l.rep t := by
    unfold Curve.run
    rw [dif_pos t.2]
  have hcl := (Classical.epsilon_spec (N4_3Rep.hasRep l)).2
  have hconst : Curve.clock l.rep ⟨x, hxI⟩ = Curve.clock l.rep ⟨y, hyI⟩ := by
    refine clock_eq_of_const l.rep (show (⟨x, hxI⟩ : I) ≤ ⟨y, hyI⟩ from hxy.le)
      fun t ht1 ht2 => ?_
    rw [← hrun t, ← hrun ⟨x, hxI⟩]
    exact h t ⟨ht1, ht2⟩
  have hL : 0 < Lc l := Lc_pos_of_nontrivial hl
  change 0 < Curve.clock l.rep 1 at hL
  have e1 : Curve.clock l.rep ⟨x, hxI⟩ = x * Curve.clock l.rep 1 := hcl ⟨x, hxI⟩
  have e2 : Curve.clock l.rep ⟨y, hyI⟩ = y * Curve.clock l.rep 1 := hcl ⟨y, hyI⟩
  rw [e1, e2] at hconst
  exact hxy.ne (mul_right_cancel₀ hL.ne' hconst)

theorem part_eq_seg (c : Curve) (a b : ℝ) : c.part a b = seg c.run a b := rfl

theorem seg_map {F G : ℝ → Sph} {φ : Sph → Sph} (hφ : ContinuousOn φ (closure half))
    (hG : Continuous G) (hGm : ∀ x, G x ∈ closure half) {a b a' b' : ℝ}
    (h : ∀ x ∈ I, φ (G (a + (b - a) * x)) = F (a' + (b' - a') * x)) :
    (seg G a b).map φ = seg F a' b' := by
  unfold seg
  rw [N4_1.map_ofFun_closed isClosed_closure.isCompact hφ (seg_cont hG a b) fun x _ => hGm _]
  exact ofFun_eqOn fun u => h u u.2

/-! ### The transport -/

variable (K : ℝ) (z : SeedList)

theorem pieceAt_eq (w : Word) (h : HField) (a : Excursion) {s t : ℝ≥0} (hst : s ≤ t) :
    pieceAt K w z h a s t = seg (path (z a.index) (radialTarget K w (z a.index) h)) s t := by
  unfold pieceAt seg path
  refine ofFun_eqOn fun u => ?_
  have e : (s + (t - s) * (u : ℝ).toNNReal : ℝ≥0) = ((s : ℝ) + ((t : ℝ) - s) * u).toNNReal := by
    apply NNReal.eq
    have h1 : (0 : ℝ) ≤ u := u.2.1
    have h2 : (s : ℝ) ≤ t := hst
    rw [Real.coe_toNNReal _ (add_nonneg s.coe_nonneg (mul_nonneg (sub_nonneg.2 h2) h1)),
      NNReal.coe_add, NNReal.coe_mul, NNReal.coe_sub hst, Real.coe_toNNReal _ h1]
  rw [e]

theorem turn_shift {r r' : Radial} {i j : ℕ} {s₀ : ℝ≥0}
    (hg : ∀ t : ℝ≥0, gapAt r i (s₀ + t) = gapAt r' j t) (u v : ℝ≥0) :
    turn r i (s₀ + u) (s₀ + v) ↔ turn r' j u v := by
  unfold turn
  rw [add_lt_add_iff_left, hg, hg]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h w hw => ?_, fun h w hw => ?_⟩
  · rw [← hg]
    exact h _ ⟨add_lt_add_right hw.1 _, add_lt_add_right hw.2 _⟩
  · have h1 : s₀ ≤ w := le_self_add.trans hw.1.le
    obtain ⟨w', rfl⟩ := exists_add_of_le h1
    rw [hg]
    exact h _ ⟨lt_of_add_lt_add_left hw.1, lt_of_add_lt_add_left hw.2⟩

/-- The excursion starts on a branch which follows probe 0 up to time `c`. -/
def LateAt (h : HField) (c : ℝ≥0) (a : Excursion) : Prop :=
  (pieceAt K (cleWord K) z h ⟨0, 0, 0⟩ 0 c).Prefix (stemAt K (cleWord K) z h a)

/-- `CutMatch` at any cut time `c`. -/
def CutMatchAt (h : HField) (c : ℝ≥0) (h' : HField) (φ : Sph → Sph) (y : SeedList) : Prop :=
  (∀ (q : ℕ) (s : ℝ≥0),
      (pieceAt K (cleWord K) z h ⟨0, 0, 0⟩ 0 c).Prefix
          (pieceAt K (cleWord K) z h ⟨q, 0, 0⟩ 0 s) →
        ∃ q' s₀, Follows K z h h' φ y q q' s₀ ∧
          pieceAt K (cleWord K) z h ⟨q, 0, 0⟩ 0 s₀ = pieceAt K (cleWord K) z h ⟨0, 0, 0⟩ 0 c) ∧
    ∀ q' : ℕ, ∃ q s₀, Follows K z h h' φ y q q' s₀ ∧
      pieceAt K (cleWord K) z h ⟨q, 0, 0⟩ 0 s₀ = pieceAt K (cleWord K) z h ⟨0, 0, 0⟩ 0 c

/-- The carrying of excursions and completions across a cut at any time. -/
theorem match_transport_at (hK : narrow K) (hz : inHalf z) (c : ℝ≥0) (h h' : HField) (φ : Sph → Sph)
    (y : SeedList) (hy : inHalf y)
    (hr : ∀ q, (radialTarget K (cleWord K) (z q) h).life = ⊤ ∧
      (radialTarget K (cleWord K) (z q) h).valid)
    (hr' : ∀ q, (radialTarget K .bare (y q) h').life = ⊤ ∧ (radialTarget K .bare (y q) h').valid)
    (hφ : ContinuousOn φ (closure half)) (hm : MapsTo φ (closure half) (closure half))
    (hinj : InjOn φ half) (hbd : ∀ x ∈ closure half \ half, φ x ∉ φ '' half)
    (hM : CutMatchAt K z h c h' φ y) :
    ∀ a, occursAt K (cleWord K) 2 z h a → LateAt K z h c a →
      ∃ b, occursAt K .bare 1 y h' b ∧
        ∀ l, completesAt K .bare 1 y h' b l → completesAt K (cleWord K) 2 z h a (l.map φ) := by
  set H : ℕ → ℝ → Sph := fun q => path (z q) (radialTarget K (cleWord K) (z q) h) with hHdef
  set G : ℕ → ℝ → Sph := fun q => path (y q) (radialTarget K .bare (y q) h') with hGdef
  have hH (q : ℕ) : Trace (H q) :=
    path_trace (hz.1.1 (mem_range_self q)) (hr q).1 (hr q).2
  have hG (q : ℕ) : Trace (G q) :=
    path_trace (hy.1.1 (mem_range_self q)) (hr' q).1 (hr' q).2
  -- pieces as segments
  have pc (a : Excursion) {s t : ℝ≥0} (hst : s ≤ t) :
      pieceAt K (cleWord K) z h a s t = seg (H a.index) s t := pieceAt_eq K z _ h a hst
  have pb (b : Excursion) {s t : ℝ≥0} (hst : s ≤ t) :
      pieceAt K .bare y h' b s t = seg (G b.index) s t := pieceAt_eq K y _ h' b hst
  -- the branches across the cut
  have hfol {q q' : ℕ} {s₀ : ℝ≥0} (hF : Follows K z h h' φ y q q' s₀) :
      ∀ τ : ℝ, 0 ≤ τ → H q (s₀ + τ) = φ (G q' τ) := by
    intro τ hτ
    have e : ((s₀ : ℝ) + τ).toNNReal = s₀ + τ.toNNReal := by
      rw [Real.toNNReal_add s₀.coe_nonneg hτ, Real.toNNReal_coe]
    change diskToHalf (z q) (pt ((radialTarget K (cleWord K) (z q) h).tip ((s₀ : ℝ) + τ).toNNReal))
      = _
    rw [e]
    exact hF.1 _
  have hmap {q q' : ℕ} {s₀ : ℝ≥0} (hF : Follows K z h h' φ y q q' s₀) {u v : ℝ} (hu : 0 ≤ u)
      (huv : u ≤ v) : (seg (G q') u v).map φ = seg (H q) (s₀ + u) (s₀ + v) := by
    refine seg_map hφ (hG q').cont (hG q').mem fun x hx => ?_
    rw [← hfol hF _ (hu.trans (lin_mem huv hx).1)]
    congr 1
    ring
  -- common initial pieces
  have hβ (q q'' : ℕ) (s₀ s₂ : ℝ≥0)
      (e1 : pieceAt K (cleWord K) z h ⟨q,0,0⟩ 0 s₀ =
        pieceAt K (cleWord K) z h ⟨0,0,0⟩ 0 (c))
      (e2 : pieceAt K (cleWord K) z h ⟨q'',0,0⟩ 0 s₂ =
        pieceAt K (cleWord K) z h ⟨0,0,0⟩ 0 (c)) :
      seg (H q) 0 s₀ = seg (H q'') 0 s₂ := by
    have := e1.trans e2.symm
    rwa [pc _ zero_le, pc _ zero_le, NNReal.coe_zero] at this
  have late (a : Excursion) (hL : LateAt K z h c a) :
      ∃ q' s₀, Follows K z h h' φ y a.index q' s₀ ∧
        pieceAt K (cleWord K) z h ⟨a.index,0,0⟩ 0 s₀ =
          pieceAt K (cleWord K) z h ⟨0,0,0⟩ 0 (c) ∧ s₀ ≤ a.s := by
    obtain ⟨q', s₀, hF, hc⟩ := hM.1 a.index a.s hL
    refine ⟨q', s₀, hF, hc, ?_⟩
    have h1 : (pieceAt K (cleWord K) z h ⟨a.index,0,0⟩ 0 s₀).Prefix
        (pieceAt K (cleWord K) z h a 0 a.s) := by
      rw [hc]
      exact hL
    rw [pc _ zero_le, pc _ zero_le, NNReal.coe_zero] at h1
    exact (hH a.index).le_of_prefix s₀.coe_nonneg a.s.coe_nonneg h1
  intro a ha hL
  obtain ⟨q', s₀, hF, hc, hs₀⟩ := late a hL
  obtain ⟨u, hu⟩ := exists_add_of_le hs₀
  have hst : a.s < a.t := ha.1
  obtain ⟨v, hv⟩ := exists_add_of_le (hs₀.trans hst.le)
  have huv : u < v := by
    rw [hu, hv] at hst
    exact lt_of_add_lt_add_left hst
  have huv' : (u : ℝ) < v := huv
  have hb : occursAt K .bare 1 y h' ⟨q', u, v⟩ := by
    have h1 : turn (radialTarget K (cleWord K) (z a.index) h) 2 (s₀ + u) (s₀ + v) := by
      rw [← hu, ← hv]
      exact ha
    exact (turn_shift hF.2 u v).1 h1
  refine ⟨⟨q', u, v⟩, hb, fun l hl => ?_⟩
  have as : ((a.s : ℝ≥0) : ℝ) = s₀ + u := by rw [hu, NNReal.coe_add]
  have at' : ((a.t : ℝ≥0) : ℝ) = s₀ + v := by rw [hv, NNReal.coe_add]
  have arcA : arcAt K (cleWord K) z h a = seg (H a.index) (s₀ + u) (s₀ + v) := by
    unfold arcAt
    rw [pc _ hst.le, as, at']
  have arcB : arcAt K .bare y h' ⟨q', u, v⟩ = seg (G q') u v := pb _ huv.le
  have stemA : stemAt K (cleWord K) z h a = seg (H a.index) 0 (s₀ + u) := by
    unfold stemAt
    rw [pc _ zero_le, as, NNReal.coe_zero]
  -- the completion of the fresh picture
  have hlh : l.trace ⊆ closure half :=
    loop_in_half K .bare 1 y h' hy hr' l ⟨_, hb, hl⟩
  have hLm : ∀ x, l.run x ∈ closure half := by
    intro x
    have e : l.run x = l.run (projIcc (0 : ℝ) 1 zero_le_one x) := by
      unfold Curve.run
      rw [dif_pos (projIcc (0 : ℝ) 1 zero_le_one x).2]
      split_ifs with h0 h1
      · rw [projIcc_of_mem zero_le_one h0]
      · rw [projIcc_of_le_left zero_le_one h1.le]
        rfl
      · have h2 : 1 ≤ x := by
          by_contra h2
          exact h0 ⟨not_lt.1 h1, (not_le.1 h2).le⟩
        rw [projIcc_of_right_le zero_le_one h2]
        rfl
    rw [e]
    exact hlh ⟨_, (projIcc (0 : ℝ) 1 zero_le_one x).2, rfl⟩
  set M : ℝ → Sph := φ ∘ l.run with hMdef
  have hMc : Continuous M := hφ.comp_continuous (run_cont l) hLm
  have hpart (w : ℝ) : (l.part 0 w).map φ = seg M 0 w := by
    rw [part_eq_seg]
    exact seg_map hφ (run_cont l) hLm fun x _ => rfl
  have hlmap : l.map φ = seg M 0 1 := by
    have e : M = fun x => M (0 + (1 - 0) * x) := by
      funext x
      rw [sub_zero, one_mul, zero_add]
    change Curve.ofFun M = Curve.ofFun fun x => M (0 + (1 - 0) * x)
    rw [← e]
  have hLnp := run_noPause hl.2.1
  have hLc : 0 < Lc l := Lc_pos_of_nontrivial hl.2.1
  -- strict pieces of the completion are strict prefixes of it
  have hstrict (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w < 1) : Curve.StrictPrefix (l.part 0 w) l := by
    refine ⟨⟨w, ⟨hw0, hw1.le⟩, rfl⟩, fun e => ?_⟩
    have h1 := congrArg Lc e
    rw [Lc_part l ⟨hw0, hw1.le⟩] at h1
    exact (mul_lt_of_lt_one_left hLc hw1).ne h1
  -- a nontrivial strict piece is a prefix of a fresh arc, as a segment of its branch
  have harc (w : ℝ) (hw0 : 0 < w) (hw1 : w < 1) :
      ∃ b, occursAt K .bare 1 y h' b ∧ sameBirthAt K .bare y h' ⟨q', u, v⟩ b ∧
        ∃ m : ℝ, (b.s : ℝ) < m ∧ m ≤ b.t ∧ l.part 0 w = seg (G b.index) b.s m := by
    obtain ⟨b, hbo, hsb, hpb⟩ := hl.2.2.2 _ (hstrict w hw0.le hw1)
    refine ⟨b, hbo, hsb, ?_⟩
    have hbst : b.s < b.t := hbo.1
    unfold arcAt at hpb
    rw [pb _ hbst.le] at hpb
    have hpn : (l.part 0 w).Nontrivial := by
      rw [part_eq_seg]
      change (seg l.run 0 w).trace.Nontrivial
      rw [seg_trace (run_cont l) hw0.le]
      by_contra hc'
      refine hLnp 0 w le_rfl hw0 hw1.le fun x hx => ?_
      exact Set.not_nontrivial_iff.1 hc' ⟨x, hx, rfl⟩ ⟨0, left_mem_Icc.2 hw0.le, rfl⟩
    exact prefix_seg (hG b.index).cont hbst ((hG b.index).noPause b.s.coe_nonneg) hpb hpn
  have hMnp : NoPause M 0 1 := by
    intro x x' hx hxx' hx1 hcon
    set x2 : ℝ := (x + x') / 2 with hx2
    have h1 : x < x2 := by linarith
    have h2 : x2 < x' := by linarith
    have h3 : x2 < 1 := h2.trans_le hx1
    have h0 : 0 < x2 := hx.trans_lt h1
    obtain ⟨b, hbo, -, m, hbm, -, hpm⟩ := harc x2 h0 h3
    rw [part_eq_seg] at hpm
    have hLnp2 : NoPause l.run 0 x2 := fun p p' hp hpp hp' => hLnp p p' hp hpp (hp'.trans h3.le)
    obtain ⟨θ, hθc, hθm, hθa, -, he⟩ := TC_of_seg_eq (run_cont l) (hG b.index).cont h0 hbm
      hLnp2 ((hG b.index).noPause b.s.coe_nonneg) hpm
    obtain ⟨q, s₃, hF3, -⟩ := hM.2 b.index
    have hsub : Icc x x2 ⊆ Icc 0 x2 := Icc_subset_Icc_left hx
    have hx0 : x ∈ Icc 0 x2 := ⟨hx, h1.le⟩
    have hx20 : x2 ∈ Icc 0 x2 := ⟨h0.le, le_rfl⟩
    have hθ0 (p : ℝ) (hp : p ∈ Icc 0 x2) : 0 ≤ θ p := by
      refine b.s.coe_nonneg.trans ?_
      rw [← hθa]
      exact hθm.monotoneOn (left_mem_Icc.2 h0.le) hp hp.1
    have hlt : θ x < θ x2 := hθm hx0 hx20 h1
    refine (hH q).noPause (a := 0) (b := s₃ + θ x2) le_rfl (s₃ + θ x) (s₃ + θ x2)
      (add_nonneg s₃.coe_nonneg (hθ0 x hx0)) (add_lt_add_right hlt _) le_rfl fun τ hτ => ?_
    have hτ' : τ - s₃ ∈ Icc (θ x) (θ x2) :=
      ⟨le_sub_iff_add_le'.2 hτ.1, sub_le_iff_le_add'.2 hτ.2⟩
    obtain ⟨p, hp, hpe⟩ := intermediate_value_Icc h1.le (hθc.mono hsub) hτ'
    have key (p : ℝ) (hp : p ∈ Icc x x2) : H q (s₃ + θ p) = M p := by
      rw [hfol hF3 _ (hθ0 p (hsub hp)), hMdef, Function.comp_apply, he (hsub hp),
        Function.comp_apply]
    have e1 : τ = s₃ + θ p := by rw [hpe]; ring
    rw [e1, key p hp, key x ⟨le_rfl, h1.le⟩]
    exact hcon p ⟨hp.1, hp.2.trans h2.le⟩
  -- prefixes of the completion are carried by `φ`
  have hpre {c : Curve} {w : ℝ} (hw0 : 0 < w) (hw1 : w ≤ 1) (e : c = l.part 0 w) :
      (c.map φ).Prefix (l.map φ) := by
    rw [e, hpart, hlmap]
    exact seg_prefix hMc hw0 hw1 hMnp
  have harcl (b : Excursion) (hbo : occursAt K .bare 1 y h' b)
      (hsb : sameBirthAt K .bare y h' ⟨q', u, v⟩ b) {q : ℕ} {s₃ : ℝ≥0}
      (hF3 : Follows K z h h' φ y q b.index s₃) :
      (seg (H q) (s₃ + b.s) (s₃ + b.t)).Prefix (l.map φ) := by
    have hbst : b.s < b.t := hbo.1
    have h1 := hl.2.2.1 b hbo hsb
    unfold arcAt at h1
    rw [pb _ hbst.le] at h1
    obtain ⟨w, hw, e⟩ := h1
    have hw0 : 0 < w := by
      rcases hw.1.lt_or_eq with h0 | h0
      · exact h0
      exfalso
      have hn := (hG b.index).nontrivial (a := (b.s : ℝ)) b.s.coe_nonneg
        (show (b.s : ℝ) < b.t from hbst)
      rw [← e, ← h0, part_eq_seg, seg_self] at hn
      change (Curve.ofFun _).trace.Nontrivial at hn
      rw [N5_2.trace_ofFun continuousOn_const] at hn
      obtain ⟨_, ⟨_, _, rfl⟩, _, ⟨_, _, rfl⟩, hne⟩ := hn
      exact hne rfl
    rw [← hmap hF3 b.s.coe_nonneg (show (b.s : ℝ) ≤ b.t from hbst.le)]
    exact hpre hw0 hw.2 e.symm
  have harcA : (arcAt K (cleWord K) z h a).Prefix (l.map φ) := by
    have hself : sameBirthAt K .bare y h' ⟨q', u, v⟩ ⟨q', u, v⟩ := by
      refine ⟨rfl, _, (hG q').nontrivial u.coe_nonneg huv', ?_⟩
      rw [arcB]
      have := seg_prefix (hG q').cont huv' le_rfl ((hG q').noPause (b := (v : ℝ)) u.coe_nonneg)
      exact ⟨this, this⟩
    rw [arcA]
    exact harcl _ hb hself hF
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : l.start = l.finish := hl.1
    rw [hlmap, seg_start hMc]
    unfold seg
    rw [Curve.finish, ← Curve.finish, N27_5.finish_ofFun' (seg_cont hMc 0 1)]
    change M 0 = M (0 + (1 - 0) * 1)
    rw [sub_zero, one_mul, zero_add]
    exact congrArg φ h1
  · have h1 := trace_prefix_subset harcA
    have h2 : (arcAt K (cleWord K) z h a).Nontrivial := by
      rw [arcA]
      exact (hH a.index).nontrivial (add_nonneg s₀.coe_nonneg u.coe_nonneg)
        (add_lt_add_right huv' _)
    exact h2.mono h1
  · -- every excursion of the same birth is a prefix
    intro a'' ha'' hsame
    have hL'' : LateAt K z h c a'' := by
      change Curve.Prefix _ (stemAt K (cleWord K) z h a'')
      rw [← hsame.1]
      exact hL
    obtain ⟨q₂, s₂, hF2, hc2, hs₂⟩ := late a'' hL''
    obtain ⟨u₂, hu₂⟩ := exists_add_of_le hs₂
    have hst'' : a''.s < a''.t := ha''.1
    obtain ⟨v₂, hv₂⟩ := exists_add_of_le (hs₂.trans hst''.le)
    have huv₂ : u₂ < v₂ := by
      rw [hu₂, hv₂] at hst''
      exact lt_of_add_lt_add_left hst''
    have huv₂' : (u₂ : ℝ) < v₂ := huv₂
    have hb₂ : occursAt K .bare 1 y h' ⟨q₂, u₂, v₂⟩ := by
      have h1 : turn (radialTarget K (cleWord K) (z a''.index) h) 2 (s₂ + u₂) (s₂ + v₂) := by
        rw [← hu₂, ← hv₂]
        exact ha''
      exact (turn_shift hF2.2 u₂ v₂).1 h1
    have as'' : ((a''.s : ℝ≥0) : ℝ) = s₂ + u₂ := by rw [hu₂, NNReal.coe_add]
    have at'' : ((a''.t : ℝ≥0) : ℝ) = s₂ + v₂ := by rw [hv₂, NNReal.coe_add]
    have arcA'' : arcAt K (cleWord K) z h a'' = seg (H a''.index) (s₂ + u₂) (s₂ + v₂) := by
      unfold arcAt
      rw [pc _ hst''.le, as'', at'']
    have stemA'' : stemAt K (cleWord K) z h a'' = seg (H a''.index) 0 (s₂ + u₂) := by
      unfold stemAt
      rw [pc _ zero_le, as'', NNReal.coe_zero]
    obtain ⟨p, hpn, hp1, hp2⟩ := hsame.2
    have hlt1 : (s₀ : ℝ) + u < s₀ + v := add_lt_add_right huv' _
    have hlt2 : (s₂ : ℝ) + u₂ < s₂ + v₂ := add_lt_add_right huv₂' _
    have hpos1 : (0 : ℝ) ≤ s₀ + u := add_nonneg s₀.coe_nonneg u.coe_nonneg
    have hpos2 : (0 : ℝ) ≤ s₂ + u₂ := add_nonneg s₂.coe_nonneg u₂.coe_nonneg
    rw [arcA] at hp1
    rw [arcA''] at hp2
    obtain ⟨m, hm1, hm2, e1⟩ := prefix_seg (hH _).cont hlt1 ((hH _).noPause hpos1) hp1 hpn
    obtain ⟨m'', hm1'', hm2'', e2⟩ := prefix_seg (hH _).cont hlt2 ((hH _).noPause hpos2) hp2 hpn
    have tc1 := TC_of_seg_eq (hH _).cont (hH _).cont hm1 hm1'' ((hH _).noPause hpos1)
      ((hH _).noPause hpos2) (e1.symm.trans e2)
    have em : m = s₀ + (m - s₀) := by ring
    have em'' : m'' = s₂ + (m'' - s₂) := by ring
    rw [em, em''] at tc1
    have hum : (u : ℝ) < m - s₀ := lt_sub_iff_add_lt'.2 hm1
    have hum'' : (u₂ : ℝ) < m'' - s₂ := lt_sub_iff_add_lt'.2 hm1''
    have tcG := TC_down hinj hbd (hG q') (hG q₂) (hfol hF) (hfol hF2) u.coe_nonneg hum
      u₂.coe_nonneg tc1
    have hstart : G q' u = G q₂ u₂ := by
      obtain ⟨θ, -, -, hθa, -, he⟩ := tcG
      have := he (left_mem_Icc.2 hum.le)
      rwa [Function.comp_apply, hθa] at this
    have hstem : seg (G q') 0 u = seg (G q₂) 0 u₂ := by
      have e0 : seg (H a.index) 0 (s₀ + u) = seg (H a''.index) 0 (s₂ + u₂) := by
        rw [← stemA, ← stemA'']
        exact hsame.1
      have hzero : (u : ℝ) = 0 → (u₂ : ℝ) = 0 →
          seg (G q') 0 u = seg (G q₂) 0 u₂ := by
        intro h1 h2
        rw [h1, h2] at hstart ⊢
        rw [seg_self, seg_self, hstart]
      rcases hpos1.lt_or_eq with hs | hs
      swap
      · have hu0 : (u : ℝ) = 0 := by linarith [s₀.coe_nonneg, u.coe_nonneg]
        rw [← hs] at e0
        have := (hH _).zero_of_seg (hH _) hpos2 e0
        exact hzero hu0 (by linarith [s₂.coe_nonneg, u₂.coe_nonneg])
      obtain ⟨hs'', θ, hθc, hθm, hθa, hθb, he⟩ := (hH _).tc (hH _) hs hpos2 e0
      have hθs : θ s₀ = s₂ :=
        theta_at (hH _) (hH _) hθc hθm hθa he s₀.coe_nonneg
          (le_add_of_nonneg_right u.coe_nonneg) s₂.coe_nonneg (hβ _ _ _ _ hc hc2)
      rcases u.coe_nonneg.lt_or_eq with hu0 | hu0
      swap
      · have h1 : (s₂ : ℝ) + u₂ = s₂ := by
          rw [← hθb, ← hu0, add_zero, hθs]
        exact hzero hu0.symm (by linarith)
      have tc2 := TC_restrict (c := (s₀ : ℝ)) (d := (s₀ : ℝ) + u) hθc hθm he s₀.coe_nonneg le_rfl
      rw [hθs, hθb] at tc2
      have tc3 := TC_down (s := (s₀ : ℝ)) (s' := (s₂ : ℝ)) (c := 0) (d := u) (c' := 0) (d' := u₂)
        hinj hbd (hG q') (hG q₂) (hfol hF) (hfol hF2) le_rfl hu0 le_rfl
        (by rwa [add_zero, add_zero])
      exact seg_eq_of_TC (hG q').cont (hG q₂).cont u.coe_nonneg tc3
    have hsb : sameBirthAt K .bare y h' ⟨q', u, v⟩ ⟨q₂, u₂, v₂⟩ := by
      have hmv : m - s₀ ≤ v := sub_le_iff_le_add'.2 hm2
      have hmv'' : m'' - s₂ ≤ v₂ := sub_le_iff_le_add'.2 hm2''
      refine ⟨?_, seg (G q') u (m - s₀), (hG q').nontrivial u.coe_nonneg hum, ?_, ?_⟩
      · unfold stemAt
        rw [pb _ zero_le, pb _ zero_le, NNReal.coe_zero]
        exact hstem
      · rw [arcB]
        exact seg_prefix (hG q').cont hum hmv ((hG q').noPause u.coe_nonneg)
      · rw [seg_eq_of_TC (hG q').cont (hG q₂).cont hum.le tcG]
        unfold arcAt
        rw [pb _ huv₂.le]
        exact seg_prefix (hG q₂).cont hum'' hmv'' ((hG q₂).noPause u₂.coe_nonneg)
    rw [arcA'']
    exact harcl _ hb₂ hsb hF2
  · -- every strict prefix is a prefix of an excursion of the same birth
    intro p hp
    obtain ⟨⟨τ, hτ, hpe⟩, hne⟩ := hp
    rcases hτ.1.lt_or_eq with hτ0 | hτ0
    swap
    · refine ⟨a, ha, ?_, ?_⟩
      · refine ⟨rfl, arcAt K (cleWord K) z h a, ?_, ?_⟩
        · rw [arcA]
          exact (hH a.index).nontrivial (add_nonneg s₀.coe_nonneg u.coe_nonneg)
            (add_lt_add_right huv' _)
        · have : (arcAt K (cleWord K) z h a).Prefix (arcAt K (cleWord K) z h a) :=
            ⟨1, right_mem_Icc.2 zero_le_one, N1_1.part_zero_one _⟩
          exact ⟨this, this⟩
      refine ⟨0, left_mem_Icc.2 zero_le_one, ?_⟩
      have h1 := harcA
      obtain ⟨w, hw, e⟩ := h1
      have hstart : (arcAt K (cleWord K) z h a).start = (l.map φ).start := by
        rw [← e, part_eq_seg, seg_start (run_cont _)]
        rfl
      rw [← hpe, ← hτ0, part_eq_seg, part_eq_seg, seg_self, seg_self]
      change Curve.ofFun (fun _ => (arcAt K (cleWord K) z h a).start) =
        Curve.ofFun (fun _ => (l.map φ).start)
      rw [hstart]
    have hpn : p ≠ l.map φ := hne
    rw [hlmap] at hpe hpn
    obtain ⟨m, hm0, hm1, em⟩ := part_seg hMc zero_lt_one hMnp (t := τ) ⟨hτ0, hτ.2⟩
    have hm1' : m < 1 := by
      refine hm1.lt_of_ne fun h1 => hpn ?_
      rw [← hpe, em, h1]
    obtain ⟨b, hbo, hsb, m', hbm, hmt, e⟩ := harc m hm0 hm1'
    obtain ⟨q, s₃, hF3, hc3⟩ := hM.2 b.index
    have hbst : b.s < b.t := hbo.1
    have hbst' : (b.s : ℝ) < b.t := hbst
    have hpe' : p = seg (H q) (s₃ + b.s) (s₃ + m') := by
      rw [← hpe, em, ← hpart, e]
      exact hmap hF3 b.s.coe_nonneg hbm.le
    set a'' : Excursion := ⟨q, s₃ + b.s, s₃ + b.t⟩ with ha''def
    have ha'' : occursAt K (cleWord K) 2 z h a'' := (turn_shift hF3.2 b.s b.t).2 hbo
    have arcA'' : arcAt K (cleWord K) z h a'' = seg (H q) (s₃ + b.s) (s₃ + b.t) := by
      unfold arcAt
      rw [pc a'' ha''.1.le]
      rfl
    have hsame : sameBirthAt K (cleWord K) z h a a'' := by
      obtain ⟨p', hpn', hp1, hp2⟩ := hsb.2
      rw [arcB] at hp1
      unfold arcAt at hp2
      rw [pb _ hbst.le] at hp2
      obtain ⟨m1, hm11, hm12, e1⟩ :=
        prefix_seg (hG q').cont huv' ((hG q').noPause u.coe_nonneg) hp1 hpn'
      obtain ⟨m2, hm21, hm22, e2⟩ :=
        prefix_seg (hG b.index).cont hbst' ((hG b.index).noPause b.s.coe_nonneg) hp2 hpn'
      have tcG := TC_of_seg_eq (hG q').cont (hG b.index).cont hm11 hm21
        ((hG q').noPause u.coe_nonneg) ((hG b.index).noPause b.s.coe_nonneg) (e1.symm.trans e2)
      have tcH := TC_up (s := (s₀ : ℝ)) (s' := (s₃ : ℝ)) (hfol hF) (hfol hF3) u.coe_nonneg
        hm11.le b.s.coe_nonneg tcG
      have hm11' : (s₀ : ℝ) + u < s₀ + m1 := add_lt_add_right hm11 _
      have hm21' : (s₃ : ℝ) + b.s < s₃ + m2 := add_lt_add_right hm21 _
      have hpos1 : (0 : ℝ) ≤ s₀ + u := add_nonneg s₀.coe_nonneg u.coe_nonneg
      have hpos3 : (0 : ℝ) ≤ s₃ + b.s := add_nonneg s₃.coe_nonneg b.s.coe_nonneg
      have stemG : seg (G q') 0 u = seg (G b.index) 0 b.s := by
        have := hsb.1
        unfold stemAt at this
        rwa [pb _ zero_le, pb _ zero_le, NNReal.coe_zero] at this
      have hβ3 : seg (H a.index) 0 s₀ = seg (H q) 0 s₃ := hβ _ _ _ _ hc hc3
      have hstem : seg (H a.index) 0 (s₀ + u) = seg (H q) 0 (s₃ + b.s) := by
        rcases u.coe_nonneg.lt_or_eq with hu0 | hu0
        swap
        · have h1 : (b.s : ℝ) = 0 := by
            rw [← hu0] at stemG
            exact (hG q').zero_of_seg (hG b.index) b.s.coe_nonneg stemG
          rw [← hu0, h1, add_zero, add_zero]
          exact hβ3
        obtain ⟨hbs0, tc0⟩ := (hG q').tc (hG b.index) hu0 b.s.coe_nonneg stemG
        have tc1 := TC_up (s := (s₀ : ℝ)) (s' := (s₃ : ℝ)) (hfol hF) (hfol hF3) le_rfl hu0.le
          le_rfl tc0
        rw [add_zero, add_zero] at tc1
        rcases s₀.coe_nonneg.lt_or_eq with h0 | h0
        · obtain ⟨-, tc2⟩ := (hH _).tc (hH _) h0 s₃.coe_nonneg hβ3
          exact seg_eq_of_TC (hH _).cont (hH _).cont hpos1
            (TC_glue s₀.coe_nonneg (le_add_of_nonneg_right u.coe_nonneg) tc2 tc1)
        · have h1 : (s₃ : ℝ) = 0 := by
            rw [← h0] at hβ3
            exact (hH _).zero_of_seg (hH _) s₃.coe_nonneg hβ3
          rw [← h0, h1] at tc1 ⊢
          exact seg_eq_of_TC (hH _).cont (hH _).cont (by simpa using u.coe_nonneg) tc1
      refine ⟨?_, seg (H a.index) (s₀ + u) (s₀ + m1),
        (hH _).nontrivial hpos1 hm11', ?_, ?_⟩
      · rw [stemA]
        unfold stemAt
        rw [pc a'' zero_le, NNReal.coe_zero]
        exact hstem
      · rw [arcA]
        exact seg_prefix (hH _).cont hm11' (add_le_add_right hm12 _) ((hH _).noPause hpos1)
      · rw [arcA'', seg_eq_of_TC (hH _).cont (hH _).cont hm11'.le tcH]
        exact seg_prefix (hH _).cont hm21' (add_le_add_right hm22 _) ((hH _).noPause hpos3)
    refine ⟨a'', ha'', hsame, ?_⟩
    rw [arcA'', hpe']
    exact seg_prefix (hH q).cont (add_lt_add_right hbm _) (add_le_add_right hmt _)
      ((hH q).noPause (add_nonneg s₃.coe_nonneg b.s.coe_nonneg))

/-- Piece 3 of `cut_transport`: the same at the cut time of level `1/(n+1)`. -/
theorem match_transport (hK : narrow K) (hz : inHalf z) (n : ℕ) (h h' : HField) (φ : Sph → Sph)
    (y : SeedList) (hy : inHalf y)
    (hr : ∀ q, (radialTarget K (cleWord K) (z q) h).life = ⊤ ∧
      (radialTarget K (cleWord K) (z q) h).valid)
    (hr' : ∀ q, (radialTarget K .bare (y q) h').life = ⊤ ∧ (radialTarget K .bare (y q) h').valid)
    (hφ : ContinuousOn φ (closure half)) (hm : MapsTo φ (closure half) (closure half))
    (hinj : InjOn φ half) (hbd : ∀ x ∈ closure half \ half, φ x ∉ φ '' half)
    (hgap : gapAt (radialTarget K (cleWord K) (z 0) h) 2 (cutTime K z h n) = 1/((n : ℝ)+1))
    (hM : CutMatch K z h n h' φ y) :
    ∀ a, occursAt K (cleWord K) 2 z h a → Late K z h n a →
      ∃ b, occursAt K .bare 1 y h' b ∧
        ∀ l, completesAt K .bare 1 y h' b l → completesAt K (cleWord K) 2 z h a (l.map φ) :=
  match_transport_at K z hK hz (cutTime K z h n) h h' φ y hy hr hr' hφ hm hinj hbd hM

end IGBlueprint.Lib.N36_3
