import IGBlueprint.Lib.N37_4FinLfa
import IGBlueprint.Lib.N37_4FinBdd

/-!
# Node 37.4: the family of charts of the last face

`Lfa.Idx`: the times after `T₀`. `invE`: the inverted ray; `Sreg`: the component of its complement with the inverted last face. `Lfa.fam`: the
inverted charts form a family with boundary values. `Lfa.exists_chart`: one chart of the half plane into the last face with these boundary
values.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N25_6Fin
open QuantumZipper (H)
open IGBlueprint.Lib.N29_7Fin (Fine Psi Vis exp_mem_D ofReal_clH convex_H exp_eq_period inv_exp vis_of_pos)

variable {e e' : PlaneRay} {T T' T₀ s₀ t₀ p : ℝ} {Y Y' : ℝ → ℝ} {U : Window} {a : Ray} {z₀ : ℂ}

/-- The inverted ray. -/
def invE (U : Window) (a : Ray) : Set ℂ := closure ((fun t => (posAt U a t)⁻¹) '' Alive U a)

/-- The component with the inverted last face. -/
def Sreg (U : Window) (a : Ray) (z₀ : ℂ) : Set ℂ := connectedComponentIn (invE U a)ᶜ z₀⁻¹

namespace Lfa
variable (F : Lfa U a T₀ s₀ t₀ z₀)
include F

theorem out_ne {w : ℂ} (hw : w ∈ Out U a) : w ≠ 0 := by
  intro h
  have h1 := F.r.out_off hw
  rw [F.r.range_iff, not_or] at h1
  exact h1.1 h

theorem out_open : IsOpen (Out U a) := by rw [← F.r.comp_out F.z]; exact F.r.open_off.connectedComponentIn

theorem out_conn : IsPreconnected (Out U a) := by rw [← F.r.comp_out F.z]; exact isPreconnected_connectedComponentIn

/-- The inverted last face. -/
theorem inv_sub {w : ℂ} (hw : w ∈ Out U a) : w⁻¹ ∈ Sreg U a z₀ := by
  have h1 : IsPreconnected ((fun w : ℂ => w⁻¹) '' Out U a) := F.out_conn.image _ fun w hw => (continuousAt_inv₀ (F.out_ne hw)).continuousWithinAt
  have h2 : (fun w : ℂ => w⁻¹) '' Out U a = (fun w : ℂ => w⁻¹) ⁻¹' Out U a := by
    ext w; constructor
    · rintro ⟨w', hw', rfl⟩; simpa using hw'
    · intro hw; exact ⟨w⁻¹, hw, inv_inv w⟩
  have h3 : IsOpen ((fun w : ℂ => w⁻¹) '' Out U a) := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨w, hw, rfl⟩
    rw [h2]
    refine (continuousAt_inv₀ (inv_ne_zero (F.out_ne hw))) (F.out_open.mem_nhds ?_)
    simpa using hw
  have h4 : Disjoint ((fun w : ℂ => w⁻¹) '' Out U a) (invE U a) := by
    refine Disjoint.closure_right (disjoint_left.2 ?_) h3
    rintro _ ⟨w, hw, rfl⟩ ⟨t, ht, he⟩
    exact F.r.out_off hw (F.r.range_iff.2 (Or.inr ⟨t, ht, (inv_injective he).symm⟩))
  exact h1.subset_connectedComponentIn (mem_image_of_mem _ F.z) (fun w hw hw' => disjoint_left.1 h4 hw hw') (mem_image_of_mem _ hw)

theorem invE_conn : IsConnected (invE U a) := by
  refine IsConnected.closure ⟨⟨_, mem_image_of_mem _ (N25_6Fin.endTime_alive (V := U) (γ := a) 0)⟩, ?_⟩
  have h1 : OrdConnected (Alive U a) := ⟨fun x _ y hy z hz => N28_2Fin.low_alive hy hz.2⟩
  exact h1.isPreconnected.image _ fun t ht => ((F.r.fine.walks.continuousAt_pos ht).inv₀ (F.r.fine.ne_zero ht)).continuousWithinAt

theorem invE_unbdd : ¬ Bornology.IsBounded (invE U a) := by
  intro hb
  obtain ⟨C, hC⟩ := hb.exists_norm_le
  have hA := N25_6Fin.endTime_alive (V := U) (γ := a) 0
  have h1 : Tendsto (posAt U a) atBot (𝓝 0) := by
    refine (F.r.fine.walks.geo 0).1.congr' ?_
    filter_upwards [Iic_mem_atBot (Ray.endTime U a 0)] with t ht
    exact (F.r.fine.walks.read ht).2.symm
  have h2 : ∀ᶠ t in atBot, ‖posAt U a t‖ < (|C| + 1)⁻¹ :=
    (tendsto_zero_iff_norm_tendsto_zero.1 h1).eventually (gt_mem_nhds (by positivity))
  obtain ⟨t, h3, h4⟩ := (h2.and (eventually_le_atBot (Ray.endTime U a 0))).exists
  have ht := N28_2Fin.low_alive hA h4
  have h5 := hC _ (subset_closure (mem_image_of_mem _ ht))
  rw [norm_inv] at h5
  have h6 : 0 < ‖posAt U a t‖ := norm_pos_iff.2 (F.r.fine.ne_zero ht)
  have h7 := (lt_inv_comm₀ h6 (by positivity)).1 h3
  linarith [le_abs_self C]

omit F in
theorem S_open : IsOpen (Sreg U a z₀) := isClosed_closure.isOpen_compl.connectedComponentIn

theorem S_sq : QuantumZipper.CA.RMT.HasHoloSqrt (Sreg U a z₀) := by
  refine QuantumZipper.CA.RMT.hasHoloSqrt_of_unbounded_compl S_open isPreconnected_connectedComponentIn fun w hw hb => F.invE_unbdd (hb.subset ?_)
  have h1 : IsPreconnected (Sreg U a z₀)ᶜ := InteractingSLE.isPreconnected_compl_connectedComponentIn isClosed_closure F.invE_conn _
  exact fun y hy => h1.subset_connectedComponentIn hw Subset.rfl fun hy' => connectedComponentIn_subset _ _ hy' hy

omit F in
theorem S_off {t : ℝ} (ht : t ∈ Alive U a) : (posAt U a t)⁻¹ ∉ Sreg U a z₀ := fun h =>
  connectedComponentIn_subset _ _ h (subset_closure (mem_image_of_mem _ ht))

end Lfa

/-- The times after `T₀`. -/
def Idx (U : Window) (a : Ray) (T₀ : ℝ) : Type := {T : ℝ // T ∈ Alive U a ∧ T₀ < T}

/-- All positions. -/
def posn (U : Window) (a : Ray) (T₀ s₀ t₀ : ℝ) : Set ℝ := ⋃ i : Idx U a T₀, pst s₀ t₀ i.1

theorem pst_mono (h : T ≤ T') : pst s₀ t₀ T ⊆ pst s₀ t₀ T' :=
  Ioo_subset_Ioo (neg_le_neg ((ik_mono _).monotone h)) ((ik_mono _).monotone h)

theorem posn_dir {q : ℝ} (hp : p ∈ posn U a T₀ s₀ t₀) (hq : q ∈ posn U a T₀ s₀ t₀) :
    ∃ i : Idx U a T₀, p ∈ pst s₀ t₀ i.1 ∧ q ∈ pst s₀ t₀ i.1 := by
  obtain ⟨i, hi⟩ := mem_iUnion.1 hp
  obtain ⟨j, hj⟩ := mem_iUnion.1 hq
  rcases le_total i.1 j.1 with h | h
  · exact ⟨j, pst_mono h hi, hj⟩
  · exact ⟨i, hi, pst_mono h hj⟩

namespace Lfa
variable (F : Lfa U a T₀ s₀ t₀ z₀)
include F

omit F in
theorem epsi_inj (m : Mate U a T e) (C : Cht e T s₀ t₀ Y) {q : ℝ} (hp : p ∈ pst s₀ t₀ T) (hq : q ∈ pst s₀ t₀ T) :
    ∃ r > 0, ∀ z ∈ H ∩ ball (Y p : ℂ) r, ∀ w ∈ H ∩ ball (Y q : ℂ) r, epsi e T z = epsi e T w → z = w := by
  have hg := m.ln.fine.gen
  have h1 := C.win hp
  have h2 := C.win hq
  have h3 : |Y p - Y q| < 2 * π := by rw [abs_lt]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  refine ⟨(2 * π - |Y p - Y q|) / 2, by linarith, fun z hz w hw h => ?_⟩
  have h4 : e.inv T (pt (Complex.exp (Complex.I * z))) = e.inv T (pt (Complex.exp (Complex.I * w))) := by
    rw [inv_exp hg (vis_of_pos hg T hz.1), inv_exp hg (vis_of_pos hg T hw.1)]; exact congrArg pt h
  have h5 := (N29_7Fin.ext_inv hg T).1.2.2.1.injOn (mem_image_of_mem _ (exp_mem_D hz.1)) (mem_image_of_mem _ (exp_mem_D hw.1)) h4
  obtain ⟨k, hk⟩ := exp_eq_period (OnePoint.coe_injective h5)
  have h6 : |z.re - w.re| < 2 * π := by
    have a1 := (Complex.abs_re_le_norm (z - Y p)).trans_lt (mem_ball_iff_norm.1 hz.2)
    have a2 := (Complex.abs_re_le_norm (w - Y q)).trans_lt (mem_ball_iff_norm.1 hw.2)
    rw [Complex.sub_re, Complex.ofReal_re] at a1 a2
    have a3 : z.re - w.re = (z.re - Y p) + (Y p - Y q) - (w.re - Y q) := by ring
    rw [a3]
    calc _ ≤ |z.re - Y p + (Y p - Y q)| + |w.re - Y q| := abs_sub _ _
      _ ≤ |z.re - Y p| + |Y p - Y q| + |w.re - Y q| := by gcongr; exact abs_add_le _ _
      _ < 2 * π := by linarith
  have h7 : z.re - w.re = 2 * π * k := by rw [hk]; simp
  have h8 : k = 0 := by
    rw [h7, abs_mul, abs_of_pos Real.two_pi_pos] at h6
    have h9 : |(k : ℝ)| < 1 := by nlinarith [Real.two_pi_pos]
    have h10 : |k| < 1 := by exact_mod_cast h9
    exact Int.abs_lt_one_iff.1 h10
  rw [hk, h8]; simp

/-- **The inverted charts form a family.** -/
theorem fam (hne : Nonempty (Idx U a T₀)) (m : Idx U a T₀ → PlaneRay) (hm : ∀ i, Mate U a i.1 (m i)) (Y : Idx U a T₀ → ℝ → ℝ)
    (C : ∀ i, Cht (m i) i.1 s₀ t₀ (Y i)) :
    Bd.Fam (Sreg U a z₀) (posn U a T₀ s₀ t₀) (fun i : Idx U a T₀ => pst s₀ t₀ i.1) (fun i z => (epsi (m i) i.1 z)⁻¹) Y where
  op := S_open
  pc := isPreconnected_connectedComponentIn
  ne := ⟨_, F.inv_sub F.z⟩
  univ := fun h => S_off (z₀ := z₀) (N25_6Fin.endTime_alive (V := U) (γ := a) 0) (h ▸ mem_univ _)
  sq := F.S_sq
  Po := isOpen_iUnion fun _ => isOpen_Ioo
  Pc := ⟨fun x hx y hy z hz => by
    obtain ⟨i, h1, h2⟩ := posn_dir hx hy
    exact mem_iUnion.2 ⟨i, ordConnected_Ioo.out h1 h2 hz⟩⟩
  P0 := by obtain ⟨i⟩ := hne; exact mem_iUnion.2 ⟨i, (C i).zero_mem⟩
  Ao := fun _ => isOpen_Ioo
  AP := fun i => subset_iUnion (fun i : Idx U a T₀ => pst s₀ t₀ i.1) i
  dir := fun p hp q hq => posn_dir hp hq
  Ym := fun i => (C i).mono
  Yc := fun i => (C i).cont
  reg := fun i p hp => by
    obtain ⟨r, hr, h1⟩ := Metric.mem_nhdsWithin_iff.1 (F.near (hm i) i.2.2 (C i) hp)
    refine ⟨r, hr, ?_, fun z hz => F.inv_sub (h1 ⟨hz.2, hz.1⟩)⟩
    exact ((epsi_diff (hm i).ln.fine.gen i.1).mono inter_subset_left).inv fun z _ => Complex.exp_ne_zero _
  inj := fun i p hp q hq => by
    obtain ⟨r, hr, h1⟩ := epsi_inj (hm i) (C i) hp hq
    exact ⟨r, hr, fun z hz w hw h => h1 z hz w hw (inv_injective h)⟩
  out := fun i p hp K hK hKc => by
    have h1 := F.lim (hm i) (C i) hp
    rcases bdp_cases (hm i) (C i) hp with ⟨-, -, h⟩ | ⟨u, hu, -, h⟩
    · rw [h] at h1
      have h2 : Tendsto (epsi (m i) i.1) (𝓝[H] (Y i p : ℂ)) (𝓝[≠] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨h1, Eventually.of_forall fun z => Complex.exp_ne_zero _⟩
      have h3 := (tendsto_inv₀_nhdsNE_zero.comp h2).eventually (Bornology.isBounded_def.1 hKc.isBounded)
      exact h3
    · rw [h] at h1
      have h2 := h1.inv₀ (F.r.fine.ne_zero hu)
      exact h2.eventually (hKc.isClosed.isOpen_compl.mem_nhds fun h3 => S_off hu (hK h3))
  con := fun i j p hp hp0 => by
    rcases le_total i.1 j.1 with h | h
    · obtain ⟨h1, h2⟩ := F.trans (hm i) (hm j) i.2.2 h (C i) (C j) hp.1 hp0
      refine ⟨_, _, id, neBot_real (Y j p), h1, tendsto_id, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with z hz using congrArg (·⁻¹) (h2 z hz)
    · obtain ⟨h1, h2⟩ := F.trans (hm j) (hm i) j.2.2 h (C j) (C i) hp.2 hp0
      refine ⟨_, id, _, neBot_real (Y i p), tendsto_id, h1, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with z hz using (congrArg (·⁻¹) (h2 z hz)).symm

/-- **A chart of the last face with the given boundary values.** -/
theorem exists_chart (hne : Nonempty (Idx U a T₀)) : ∃ (φ : ℂ → ℂ) (g : ℝ → ℝ), DifferentiableOn ℂ φ H ∧ InjOn φ H ∧ MapsTo φ H (Out U a) ∧
    StrictMonoOn g (posn U a T₀ s₀ t₀) ∧ ContinuousOn g (posn U a T₀ s₀ t₀) ∧ g 0 = 0 ∧
    ∀ p ∈ posn U a T₀ s₀ t₀, Tendsto φ (𝓝[H] (g p : ℂ)) (𝓝 (bdp U a s₀ t₀ p)) := by
  choose m hm using fun i : Idx U a T₀ => F.r.mate i.1 i.2.1
  choose Y C using fun i : Idx U a T₀ => F.cht (hm i) i.2.2
  obtain ⟨φ, g, h1, h2, h3, h4, h5, h6, h7⟩ := (F.fam hne m hm Y C).exists_thin (Q := {w | w⁻¹ ∈ Out U a}) fun i p hp => by
    filter_upwards [F.near (hm i) i.2.2 (C i) hp] with z hz
    show ((epsi (m i) i.1 z)⁻¹)⁻¹ ∈ Out U a
    rw [inv_inv]; exact hz
  have h0 : ∀ z ∈ H, φ z ≠ 0 := fun z hz h => F.out_ne (h3 hz) (by rw [h, inv_zero])
  refine ⟨fun z => (φ z)⁻¹, g, h1.inv h0, fun z hz w hw h => h2 hz hw (inv_injective h), h3, h4, h5, h6, fun p hp => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 hp
  have h8 : Tendsto (fun w : ℂ => w⁻¹) (map (fun z => (epsi (m i) i.1 z)⁻¹) (𝓝[H] (Y i p : ℂ))) (𝓝 (bdp U a s₀ t₀ p)) := by
    refine tendsto_map'_iff.2 ((F.lim (hm i) (C i) hi).congr fun z => ?_)
    show _ = ((epsi (m i) i.1 z)⁻¹)⁻¹
    rw [inv_inv]
  exact h8.comp (h7 i p hi)

end Lfa
end IGBlueprint.Lib.N37_4Fin
