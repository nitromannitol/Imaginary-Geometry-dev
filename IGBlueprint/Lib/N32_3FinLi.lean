import IGBlueprint.Lib.N32_3FinPl
import IGBlueprint.Lib.N29_11FinLog

/-!
# Node 32.3, step `PastStep`: the lift of the past fills one closed band

`bk τ x = τ - exp (-x)` runs through the times before `τ`. `past_lift`: the past of `v`, in the logarithmic chart about `v`, has a
lift which visits every past seed at its place in the open strip `0`. `past_band`: the closure of this lift is the closed band.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N32_3Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N31_6Fin
open IGBlueprint.Lib.N32_1Fin hiding CodeStep
open IGBlueprint.Lib.N32_2Fin (Full)
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)

variable {k : ℝ} {e e' : ℂ → PlaneRay} {S : Set ℂ} {c : Contour} {T : ℂ → ℝ} {u w v : ℂ} {d : ℤ}

/-- The times before `τ`. -/
def bk (τ x : ℝ) : ℝ := τ - Real.exp (-x)

theorem bk_lt (τ x : ℝ) : bk τ x < τ := sub_lt_self _ (Real.exp_pos _)

theorem bk_mono (τ : ℝ) : StrictMono (bk τ) := fun x y h => by
  have : Real.exp (-y) < Real.exp (-x) := Real.exp_lt_exp.2 (neg_lt_neg h)
  unfold bk; linarith

theorem bk_cont (τ : ℝ) : Continuous (bk τ) := by unfold bk; fun_prop

theorem bk_surj {τ t : ℝ} (h : t < τ) : ∃ x, bk τ x = t :=
  ⟨-Real.log (τ - t), by unfold bk; rw [neg_neg, Real.exp_log (sub_pos.2 h)]; ring⟩

theorem turn_add (m n : ℤ) : turn (m + n) = turn m + turn n := by unfold turn; push_cast; ring

theorem turn_inj {m n : ℤ} (h : turn m = turn n) : m = n := by
  unfold turn fullTurn at h
  have h4 : (m : ℂ) = n := by simpa [Real.pi_ne_zero, Complex.I_ne_zero] using h
  exact_mod_cast h4

/-- A branch of the logarithm on a disc. -/
theorem disc_log {q₀ : ℂ} (h : q₀ ≠ v) : ∃ (D : Set ℂ) (ℓ : ℂ → ℂ), IsOpen D ∧ q₀ ∈ D ∧ ContinuousOn ℓ D ∧
    ∀ q ∈ D, Complex.exp (ℓ q) + v = q := by
  have h0 : q₀ - v ≠ 0 := sub_ne_zero.2 h
  have h1 : 0 < ‖q₀ - v‖ := norm_pos_iff.2 h0
  have h2 : ∀ q ∈ Metric.ball q₀ ‖q₀ - v‖, (q - v) / (q₀ - v) ∈ Complex.slitPlane := fun q hq => by
    have h3 : (q - v) / (q₀ - v) = 1 + (q - q₀) / (q₀ - v) := by field_simp; ring
    rw [h3]
    refine Complex.mem_slitPlane_of_norm_lt_one ?_
    rw [norm_div, div_lt_one h1, ← dist_eq_norm]; exact hq
  refine ⟨_, fun q => Complex.log ((q - v) / (q₀ - v)) + Complex.log (q₀ - v), Metric.isOpen_ball, Metric.mem_ball_self h1,
    (ContinuousOn.clog (by fun_prop) h2).add continuousOn_const, fun q hq => ?_⟩
  rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero (h2 q hq)), Complex.exp_log h0, div_mul_cancel₀ _ h0,
    sub_add_cancel]

/-- A past seed has a place in the open band. -/
theorem past_place (W : World k e e' S) (hu : u ∈ S) (hv : v ∈ S) (hd : Alt (e v) (e' v) d) (h : Lt e u v) :
    ∃ a ∈ Bnd e e' d 0 v, a ∈ Gap (e v) 0 ∧ Complex.exp a + v = u := by
  obtain ⟨a, ha, h1⟩ := (region W hu hv h.1 hd 0).1.1 h.2
  exact ⟨a, ha, ⟨ha.1, (sand hd 0).2 ha.2⟩, h1⟩

/-- Between two past times a seed is visited. -/
theorem past_seed (hS : Dense S) (F : Full e e' S c T) (hv : v ∈ S) {x y : ℝ} (h : x < y) :
    ∃ u ∈ S, Lt e u v ∧ ∃ z ∈ Ioo x y, bk (T v) z = T u := by
  obtain ⟨_, ⟨h1, h2⟩, u, hu, rfl⟩ := F.thru.dense.inter_open_nonempty _ isOpen_Ioo (nonempty_Ioo.2 (bk_mono (T v) h))
  have h3 := h2.trans (bk_lt _ _)
  obtain ⟨z, hz⟩ := bk_surj h3
  exact ⟨u, hu, (F.thru.lt u hu v hv).2 h3, z, ⟨(bk_mono (T v)).lt_iff_lt.1 (hz ▸ h1), (bk_mono (T v)).lt_iff_lt.1 (hz ▸ h2)⟩, hz⟩

/-- The displacement is locally constant. -/
theorem past_loc (W : World k e e' S) (hS : Dense S) (F : Full e e' S c T) (hv : v ∈ S) {b : ℝ → ℂ} (hb : Continuous b)
    (hp : ∀ x, Complex.exp (b x) + v = c.η (bk (T v) x)) (x₀ : ℝ) :
    ∃ (n : ℤ) (ε : ℝ), 0 < ε ∧ ∀ y ∈ Ioo (x₀ - ε) (x₀ + ε), ∀ u ∈ S, Lt e u v → ∀ a ∈ Gap (e v) 0, Complex.exp a + v = u →
      bk (T v) y = T u → b y = a + turn n := by
  have hne : c.η (bk (T v) x₀) ≠ v := fun h => (bk_lt _ _).ne (F.once v hv _ h)
  obtain ⟨D, ℓ, hD, h0, hℓ, hexp⟩ := disc_log hne
  have hyc : Continuous fun x => c.η (bk (T v) x) := F.thru.cont.comp (bk_cont _)
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 (hD.preimage hyc) x₀ h0
  rw [Real.ball_eq_Ioo] at hsub
  have : PreconnectedSpace (Ioo (x₀ - ε) (x₀ + ε)) := Subtype.preconnectedSpace isPreconnected_Ioo
  obtain ⟨n, hn⟩ := lifts_differ (X := Ioo (x₀ - ε) (x₀ + ε)) (f := fun x => b x) (g := fun x => ℓ (c.η (bk (T v) x)))
    (hb.comp continuous_subtype_val) (hℓ.comp_continuous (hyc.comp continuous_subtype_val) fun x => hsub x.2)
    (fun x => add_right_cancel (b := v) ((hp x).trans (hexp _ (hsub x.2)).symm))
    ⟨x₀, by linarith, by linarith⟩
  obtain ⟨d, hd⟩ := W.alt v hv
  obtain ⟨w, hw, hwv, z, hz, hzw⟩ := past_seed hS F hv (show x₀ - ε < x₀ + ε by linarith)
  obtain ⟨a', -, ha', hau'⟩ := past_place W hw hv hd hwv
  have hval : ∀ {y : ℝ} {u : ℂ}, u ∈ S → bk (T v) y = T u → c.η (bk (T v) y) = u := fun hu h => by
    rw [h]; exact F.thru.val _ hu
  have hℓw : Complex.exp (ℓ w) = Complex.exp a' := by
    have : Complex.exp (ℓ (c.η (bk (T v) z))) + v = c.η (bk (T v) z) := hexp _ (hsub hz)
    rw [hval hw hzw] at this
    exact add_right_cancel (this.trans hau'.symm)
  obtain ⟨m, hm⟩ := exists_turn hℓw
  have seg : ∀ {y y' : ℝ} {u u' : ℂ}, y ∈ Ioo (x₀ - ε) (x₀ + ε) → y' ∈ Ioo (x₀ - ε) (x₀ + ε) → bk (T v) y = T u →
      bk (T v) y' = T u' → c.η '' Icc (T u) (T u') ⊆ D := fun {y y' u u'} hy hy' h h' => by
    rintro _ ⟨t, ht, rfl⟩
    rw [← h, ← h'] at ht
    obtain ⟨x, rfl⟩ := bk_surj (ht.2.trans_lt (bk_lt _ _))
    exact hsub ⟨hy.1.trans_le ((bk_mono (T v)).le_iff_le.1 ht.1), ((bk_mono (T v)).le_iff_le.1 ht.2).trans_lt hy'.2⟩
  refine ⟨m + n, ε, hε, fun y hy u hu huv a ha hau hyu => ?_⟩
  have h1 : b y = ℓ (c.η (bk (T v) y)) + turn n := hn ⟨y, hy⟩
  have h2 : ℓ u - a = ℓ w - a' := by
    rcases lt_trichotomy (T u) (T w) with h | h | h
    · exact place_step W hS F hu hw hv ((F.thru.lt u hu w hw).2 h) huv hwv hℓ hD hexp (seg hy hz hyu hzw) ha hau ha' hau'
    · have h3 : u = w := by rw [← F.thru.val u hu, h, F.thru.val w hw]
      subst h3
      rw [place_unique W hv ha' ⟨subset_closure ha.1, subset_closure ha.2⟩ (hau.trans hau'.symm)]
    · exact (place_step W hS F hw hu hv ((F.thru.lt w hw u hu).2 h) hwv huv hℓ hD hexp (seg hz hy hzw hyu) ha' hau' ha hau).symm
  rw [h1, hval hu hyu, turn_add]
  linear_combination h2 + hm

/-- **The past has a lift through the places of the past seeds.** -/
theorem past_lift (W : World k e e' S) (hS : Dense S) (F : Full e e' S c T) (hv : v ∈ S) :
    ∃ b : ℝ → ℂ, Continuous b ∧ (∀ x, Complex.exp (b x) + v = c.η (bk (T v) x)) ∧ ∀ y, ∀ u ∈ S, Lt e u v →
      ∀ a ∈ Gap (e v) 0, Complex.exp a + v = u → bk (T v) y = T u → b y = a := by
  obtain ⟨b, hb, hp⟩ := exists_log (z := v) (F.thru.cont.comp (bk_cont (T v)))
    fun x h => (bk_lt _ _).ne (F.once v hv _ h)
  have hp' : ∀ x, Complex.exp (b x) + v = c.η (bk (T v) x) := congrFun hp
  choose N ε hε hN using past_loc W hS F hv hb hp'
  obtain ⟨d, hd⟩ := W.alt v hv
  have hloc : IsLocallyConstant N := by
    refine (IsLocallyConstant.iff_eventually_eq N).2 fun x => ?_
    filter_upwards [Ioo_mem_nhds (show x - ε x < x by linarith [hε x]) (show x < x + ε x by linarith [hε x])] with x' hx'
    obtain ⟨u, hu, huv, z, hz, hzu⟩ := past_seed hS F hv
      (show max (x - ε x) (x' - ε x') < min (x + ε x) (x' + ε x') from
        (max_lt hx'.1 (by linarith [hε x'])).trans (lt_min hx'.2 (by linarith [hε x'])))
    obtain ⟨a, -, ha, hau⟩ := past_place W hu hv hd huv
    have h1 := hN x z ⟨(le_max_left _ _).trans_lt hz.1, hz.2.trans_le (min_le_left _ _)⟩ u hu huv a ha hau hzu
    have h2 := hN x' z ⟨(le_max_right _ _).trans_lt hz.1, hz.2.trans_le (min_le_right _ _)⟩ u hu huv a ha hau hzu
    exact turn_inj (add_left_cancel (h2.symm.trans h1))
  refine ⟨fun x => b x + turn (-N 0), hb.add continuous_const, fun x => by rw [exp_turn]; exact hp' x,
    fun y u hu huv a ha hau hyu => ?_⟩
  show b y + turn (-N 0) = a
  rw [hN y y ⟨by linarith [hε y], by linarith [hε y]⟩ u hu huv a ha hau hyu, hloc.apply_eq_of_preconnectedSpace y 0, add_assoc,
    ← turn_add, add_neg_cancel, turn_zero, add_zero]

/-- **The lift of the past fills the closed band.** -/
theorem past_band (W : World k e e' S) (hS : Dense S) (F : Full e e' S c T) (hv : v ∈ S) (hd : Alt (e v) (e' v) d)
    {b : ℝ → ℂ} (hb : Continuous b) (h : ∀ y, ∀ u ∈ S, Lt e u v → ∀ a ∈ Gap (e v) 0, Complex.exp a + v = u →
      bk (T v) y = T u → b y = a) : closure (range b) = closure (Bnd e e' d 0 v) := by
  refine Subset.antisymm (closure_minimal ?_ isClosed_closure) (closure_minimal ?_ isClosed_closure)
  · rintro _ ⟨x, rfl⟩
    have h1 : x ∈ closure {y | b y ∈ Bnd e e' d 0 v} := Metric.mem_closure_iff.2 fun ε hε => by
      obtain ⟨u, hu, huv, z, hz, hzu⟩ := past_seed hS F hv (show x < x + ε by linarith)
      obtain ⟨a, haB, ha, hau⟩ := past_place W hu hv hd huv
      refine ⟨z, ?_, by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hz.1, hz.2]⟩
      show b z ∈ Bnd e e' d 0 v
      rw [h z u hu huv a ha hau hzu]; exact haB
    exact map_mem_closure hb h1 fun _ h => h
  · have h1 : Dense ((fun a : ℂ => Complex.exp a + v) ⁻¹' S) := hS.preimage (open_shift v)
    refine (h1.open_subset_closure_inter (open_bnd W hv)).trans (closure_mono ?_)
    rintro a ⟨haB, haS⟩
    have ha : a ∈ Gap (e v) 0 := ⟨haB.1, (sand hd 0).2 haB.2⟩
    have huv : Lt e (Complex.exp a + v) v := lt_of_lf W haS hv hd ⟨a, haB, rfl⟩
    obtain ⟨y, hy⟩ := bk_surj ((F.thru.lt _ haS v hv).1 huv)
    exact ⟨y, h y _ haS huv a ha rfl hy⟩

end IGBlueprint.Lib.N32_3Fin
