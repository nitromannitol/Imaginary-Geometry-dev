import IGBlueprint.Lib.N56_6FinBnk
import IGBlueprint.Lib.N56_6FinAsm
import IGBlueprint.Lib.N56_6FinDim
import IGBlueprint.Lib.N38_6FinFresh
import IGBlueprint.Lib.N54_2Fin

/-!
# Node 56.6: the levels at a cut of the ray

`exists_sd`: the last old sheet at a contact which is visited before and after the cut. `cutStep`: the local dimensions for the reciprocal path at
the cut `0`. `richStep`: a point with the maximal number `M` of visits gives, at each cut between its first two visits, a circle point with `M - 1`
visits.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N56_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N56_4Fin (Ch Cl lgm An an_real)
open IGBlueprint.Lib.N54_2Fin (deck_two)
open IGBlueprint.Lib.N29_1 (upSet downSet)

variable {e : PlaneRay} {u v : ℂ} {s : ℝ}

/-- The two cases of the last old sheet, for all levels. -/
def Old (e : PlaneRay) (u : ℂ) (s : ℝ) : Prop :=
  (∀ j : ℕ, 1 ≤ j → Sd e u s (downSet e.tipLog) (range (deck (-j) ∘ e.tipLog)) (fun k => 0 < k) j) ∨
  (∀ j : ℕ, 1 ≤ j → Sd e u s (upSet e.tipLog) (range (deck j ∘ e.tipLog)) (fun k => k < 0) j)

/-- **The last old sheet at a contact.** -/
theorem exists_sd (G : Good e) (hs : ∀ k t, e.tipLog t = deck k v → t ≠ s) {t₀ : ℝ} (h0 : e.tipLog t₀ = v) (hts : t₀ < s) :
    ∃ m : ℤ, Old e (deck m v) s ∧ ((∃ k t, e.tipLog t = deck k (deck m v) ∧ s < t) ↔ ∃ k t, e.tipLog t = deck k v ∧ s < t) := by
  obtain ⟨N, hN⟩ := G.finite_sheets v
  have hv : v ∈ ball v 1 := mem_ball_self one_pos
  have hcomp : ∀ m k t, e.tipLog t = deck k (deck m v) ↔ e.tipLog t = deck (m + k) v := fun m k t => by rw [deck_two]
  have hiff : ∀ m, (∃ k t, e.tipLog t = deck k (deck m v) ∧ s < t) ↔ ∃ k t, e.tipLog t = deck k v ∧ s < t := fun m => by
    constructor
    · rintro ⟨k, t, h1, h2⟩; exact ⟨m + k, t, (hcomp m k t).1 h1, h2⟩
    · rintro ⟨k, t, h1, h2⟩; exact ⟨k - m, t, (hcomp m _ t).2 (by rw [h1]; congr 1; ring), h2⟩
  let A : Set ℤ := {k | ∃ t, t < s ∧ e.tipLog t = deck k v}
  have hAf : A.Finite := N.finite_toSet.subset fun k ⟨t, _, h⟩ => hN v hv k t h
  have hA0 : A.Nonempty := ⟨0, t₀, hts, by rw [deck_z]; exact h0⟩
  rcases G.mono v with hm | hm
  · obtain ⟨m, ⟨r, hr, hrm⟩, hmax⟩ := hAf.exists_maximal hA0
    refine ⟨m, .inl fun j hj => sd_up G hj ⟨r, hrm⟩ (fun k t hk ht => ?_) fun k t hk ht => ?_, hiff m⟩
    · have ht := (hcomp m k t).1 ht
      refine lt_of_le_of_ne (not_lt.1 fun h => ?_) (hs _ t ht).symm
      have := hmax (y := m + k) ⟨t, h, ht⟩ (by show m ≤ m + k; omega)
      have : m + k ≤ m := this
      omega
    · have ht := (hcomp m k t).1 ht
      rcases (not_lt.1 hk).lt_or_eq with h | h
      · exact (hm (m + k) m t r (by omega) ht hrm).trans hr
      · rw [h, add_zero] at ht; rw [G.time_eq ht hrm]; exact hr
  · obtain ⟨m, ⟨r, hr, hrm⟩, hmin⟩ := hAf.exists_minimal hA0
    refine ⟨m, .inr fun j hj => sd_dn G hj ⟨r, hrm⟩ (fun k t hk ht => ?_) fun k t hk ht => ?_, hiff m⟩
    · have ht := (hcomp m k t).1 ht
      refine lt_of_le_of_ne (not_lt.1 fun h => ?_) (hs _ t ht).symm
      have := hmin (y := m + k) ⟨t, h, ht⟩ (by show m + k ≤ m; omega)
      have : m ≤ m + k := this
      omega
    · have ht := (hcomp m k t).1 ht
      rcases (not_lt.1 hk).lt_or_eq with h | h
      · exact (hm m (m + k) r t (by omega) hrm ht).trans hr
      · rw [← h, add_zero] at ht; rw [G.time_eq ht hrm]; exact hr

/-- **The local dimension at a circle point**, in the angle. -/
theorem loc_dim (G : Good e) {S B : Set ℂ} {later : ℤ → Prop} {j : ℕ} (Q : Sd e u s S B later j) {b : ℝ → ℂ} {d : ℝ} (hB : B = range b)
    (hC : Cl d e.tipLog S b) {k : ℤ} {r : ℝ≥0} (h : e.tipLog (s + r) = deck k u) (hr : 0 < r) :
    ∃ (θ : ℝ) (I : Set ℝ), IsOpen I ∧ θ ∈ I ∧ cis θ = tp e s r ∧ ∀ I' ⊆ I, IsOpen I' →
      dimH {x ∈ I' | cis x ∈ Lv (e.inward s).W j} ≤ ENNReal.ofReal d ∧
        ({x ∈ I' | cis x ∈ Lv (e.inward s).W j}.Nonempty → dimH {x ∈ I' | cis x ∈ Lv (e.inward s).W j} = ENNReal.ofReal d) := by
  obtain ⟨F, ε, N⟩ := exists_nbh G Q
  have hk : later k := by
    by_contra hk
    have := Q.pre k _ hk h
    linarith [r.coe_nonneg]
  obtain ⟨δ, C⟩ := N.chart G Q hk h
  have h0 : F u ∈ ball (0:ℂ) ε := by rw [N.zero]; exact mem_ball_self N.pos
  have hz := (N.circ G h0 Q.on h).1
  have hθ : cis (tp e s r).arg = tp e s r := (N45_1Fin.eq_cis_arg (mem_sphere_zero_iff_norm.1 hz)).symm
  obtain ⟨I, hI, hθI, hsub, hch⟩ := crt_bank C N.toNbh (G.base s).ext (inv_diff G.gen s) hθ
  refine ⟨_, I, hI, hθI, hθ, fun I' hI' hIo => ?_⟩
  have h2 := hC I' hIo _ (hch I' hI')
  have e1 : {x ∈ I' | cis x ∈ Lv (e.inward s).W j} = {x ∈ I' | lgm u (e.inv s (pt (An (x:ℂ)))) ∈ range b} := by
    ext x
    refine and_congr_right fun hx => ?_
    rw [an_real, N.iff G Q C (hsub x (hI' hx)), hB]
  rw [e1]; exact h2

/-- **The local dimensions at a cut** which is not a visit of a multiple point. -/
theorem dm_cut (G : Good e) {k ρ : ℝ} (hac : accesses (e.inv s) (pt (e.η s)) = {cpt (e.w s)})
    (hC : ∀ j : ℕ, 1 ≤ j → j < Mx k ρ → Cl (circleDimension k ρ j) e.tipLog (upSet e.tipLog) (deck j ∘ e.tipLog) ∧
      Cl (circleDimension k ρ j) e.tipLog (downSet e.tipLog) (deck (-j) ∘ e.tipLog)) : Dm k ρ (e.inward s).W := by
  intro j h1 h2 U hU hne
  have bs := G.base s
  refine dim_of (fun z hz => ?_) hU hne
  obtain ⟨hzc, hz0, t, ht, htz⟩ := hz
  set r := t ⟨0, h1⟩ with hr
  have hrz : tp e s r = z := htz _
  have hr0 : 0 < r := pos_iff_ne_zero.2 fun h => hz0 (by rw [← hrz, h]; exact N38_6Fin.tip_zero bs.gen)
  have hmem := N28_1Fin.trace_of_tip_circle G.gen (s := s) (v := r) (by show tp e s r ∈ circle; rw [hrz]; exact hzc)
  obtain ⟨t₀, ht₀, hte⟩ := hmem.resolve_left (G.fine.ne _)
  have hsη : e.η s ≠ e.η (s + r) := fun h => by
    have h3 : pt z ∈ accesses (e.inv s) (pt (e.η s)) :=
      ⟨⟨z, hzc, rfl⟩, by rw [← hrz, bs.val, h]⟩
    rw [hac] at h3
    have h4 : (e.inward s).W 0 = e.w s := by
      show e.w s - (e.U (s + ((0:ℝ≥0) : ℝ)) - e.U s) = _; simp
    exact hz0 (by rw [h4]; exact OnePoint.coe_injective h3)
  have hts : t₀ < s := lt_of_le_of_ne ht₀ fun h => hsη (by rw [← hte, h])
  obtain ⟨n, hn⟩ := G.sheet_at (v := e.tipLog t₀) (t := s + r) (by rw [G.fine.exp]; exact hte.symm)
  obtain ⟨m, hO, -⟩ := exists_sd G (v := e.tipLog t₀) (s := s) (fun k t h hts => hsη (by
    rw [← hte, ← G.fine.exp t₀, ← G.fine.exp s, ← hts, h, N29_5Fin.exp_deck])) rfl hts
  have hn' : e.tipLog (s + r) = deck (n - m) (deck m (e.tipLog t₀)) := by rw [deck_two, hn]; congr 1; ring
  rw [← hrz]
  rcases hO with hO | hO
  · exact loc_dim G (hO j h1) rfl (hC j h1 h2).2 hn' hr0
  · exact loc_dim G (hO j h1) rfl (hC j h1 h2).1 hn' hr0

/-- The seed with the law of the ray. -/
theorem seed_law {k : ℝ} (hk : flowing k) (ρ μ : ℝ) (hr : -2 < ρ) : ∃ p : Seed, p.good ∧ p.q = k ∧ p.ρ = ρ ∧ p.r = (ρ + 2) * lam k ∧
    p.rayLaw = wpLaw k ρ μ := by
  have hs : 0 < Real.sqrt k := Real.sqrt_pos.2 hk.1
  refine ⟨⟨k, ρ, -μ * Real.sqrt k⟩, ⟨hk.1, hr⟩, rfl, rfl, rfl, ?_⟩
  have : (⟨k, ρ, -μ * Real.sqrt k⟩ : Seed).μ = μ := by
    show -(-μ * Real.sqrt k) / Real.sqrt k = μ
    field_simp
  unfold Seed.rayLaw
  rw [this]

theorem ae_good {k ρ : ℝ} (hk : flowing k) (hr : -2 < ρ) (μ : ℝ) : ∀ᵐ e ∂wpLaw k ρ μ, Good e := by
  obtain ⟨p, hp, h1, -, -, h4⟩ := seed_law hk ρ μ hr
  rw [← h4]
  exact (N54_2Fin.order_step hp (by rw [h1]; exact hk.2)).mono fun e h => ⟨h.1, h.2.1, h.2.2⟩

theorem side_dim {k ρ : ℝ} (hk : flowing k) (j : ℕ) : oneSidedDimension k (j * ((ρ + 2) * lam k)) = circleDimension k ρ j := by
  have h := (lam_pos hk).ne'
  unfold oneSidedDimension circleDimension
  rw [← mul_assoc, mul_div_cancel_right₀ _ h]

theorem lt_lp {k ρ : ℝ} (hk : flowing k) (hr : -2 < ρ) {j : ℕ} (hj : j < Mx k ρ) : j * ((ρ + 2) * lam k) < 2 * lp k := by
  rw [N54_1Fin.half_lam hk, ← mul_assoc]
  exact mul_lt_mul_of_pos_right ((lt_M hk hr).1 hj) (lam_pos hk)

/-- **`CutStep` holds.** -/
theorem cutStep : CutStep := by
  intro k ρ μ hk hr
  obtain ⟨p, hp, h1, h2, h3, h4⟩ := seed_law hk ρ μ hr
  have hc := ray_cl hp (by rw [h1]; exact hk.2)
  rw [h4] at hc
  filter_upwards [ae_good hk hr μ, hc, N38_6Fin.freshStep k ρ μ hk.1 hr 0] with e G h5 h6
  refine dm_cut G (N38_6Fin.accessStep e G.gen 0 h6.1 h6.2) fun j h7 h8 => ?_
  have h9 := h5 j h7 (by rw [h1, h3]; exact lt_lp hk hr h8)
  rw [h1, h3, side_dim hk] at h9
  exact h9

/-- A contact of the old sheet with `j` later sheets is a circle point with `j` visits. -/
theorem lv_of_old (G : Good e) {S B : Set ℂ} {later : ℤ → Prop} {j : ℕ} (Q : Sd e u s S B later j) (hu : u ∈ B) {k : ℤ} {t : ℝ}
    (hk : later k) (h : e.tipLog t = deck k u) : (Lv (e.inward s).W j).Nonempty := by
  obtain ⟨F, ε, N⟩ := exists_nbh G Q
  have hst := Q.new k t hk h
  let r : ℝ≥0 := ⟨t - s, by linarith⟩
  have h : e.tipLog (s + r) = deck k u := by rw [show s + (r:ℝ) = t from add_sub_cancel s t]; exact h
  obtain ⟨δ, C⟩ := N.chart G Q hk h
  have h0 : F u ∈ ball (0:ℂ) ε := by rw [N.zero]; exact mem_ball_self N.pos
  obtain ⟨h1, h2⟩ := N.circ G h0 Q.on h
  refine ⟨_, (N.iff G Q C ⟨h1, mem_ball_self C.pos⟩).2 ?_⟩
  rw [h2, N56_4Fin.lgm_exp (mem_ball_self one_pos)]
  exact hu

/-- **`RichStep` holds.** -/
theorem richStep : RichStep := by
  intro k ρ μ hk hr hM
  obtain ⟨p, hp, h1, h2, h3, h4⟩ := seed_law hk ρ μ hr
  have hk4 : p.q < 4 := by rw [h1]; exact hk.2
  obtain ⟨m, hm⟩ : ∃ m : ℕ, Mx k ρ = m + 2 := ⟨Mx k ρ - 2, by omega⟩
  have hlt := lt_lp hk hr (j := m + 1) (by omega)
  have hlt1 := lt_lp hk hr (j := 1) (by omega)
  have hf := N54_2Fin.folds_all hp hk4 (N54_2Fin.first_step hp hk4 (by rw [h1, h3]; push_cast at hlt1; linarith)) (N54_2Fin.zero_one_step hp hk4)
    (N54_2Fin.over_step hp hk4) (N54_2Fin.under_step hp hk4) m (by rw [h1, h3]; push_cast at hlt; exact hlt)
  rw [h4] at hf
  filter_upwards [ae_good hk hr μ, hf] with e G ⟨a, b, hab⟩
  have hab : e.tipLog a = deck ((m:ℤ) + 1) (e.tipLog b) := hab
  have hmm : Mx k ρ - 1 = m + 1 := by omega
  rw [hmm]
  set v := e.tipLog b with hv
  have hb : e.tipLog b = deck 0 v := (deck_z v).symm
  rcases G.mono v with hO | hO
  · obtain ⟨c, hc⟩ := G.between (m := 0) (n := m + 1) (k := 1) (by omega) (by omega) hb hab
    obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn (hO 0 1 b c one_pos hb hc)
    refine ⟨s, lv_of_old G (sd_up G (j := m + 1) (u := v) (by omega) ⟨b, rfl⟩ (fun k t hk ht => ?_) fun k t hk ht => ?_) ?_ one_pos hc⟩
    · rcases (show (1:ℤ) ≤ k from hk).lt_or_eq with h | h
      · exact hs2.trans (hO 1 k c t h hc ht)
      · rw [← h] at ht; rwa [G.time_eq ht hc]
    · rcases (not_lt.1 hk).lt_or_eq with h | h
      · exact (hO k 0 t b h ht hb).trans hs1
      · rw [h] at ht; rwa [G.time_eq ht hb]
    · exact ⟨a, by show deck (-((m + 1 : ℕ) : ℤ)) (e.tipLog a) = v; rw [hab]; push_cast; exact deck_nn _ _⟩
  · set w := deck ((m:ℤ) + 1) v with hw
    have hc : ∀ k t, e.tipLog t = deck k w ↔ e.tipLog t = deck (m + 1 + k) v := fun k t => by rw [hw, deck_two]
    obtain ⟨c, hc'⟩ := G.between (m := 0) (n := m + 1) (k := m) (by omega) (by omega) hb hab
    obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn (hO m (m + 1) c a (by omega) hc' hab)
    refine ⟨s, lv_of_old G (sd_dn G (j := m + 1) (u := w) (by omega) ⟨a, hab⟩ (fun k t hk ht => ?_) fun k t hk ht => ?_) ?_
      (show (-1:ℤ) < 0 by omega) (t := c) ((hc _ _).2 (by rw [hc']; congr 1; ring))⟩
    · have ht := (hc k t).1 ht
      rcases (show k ≤ -1 by omega).lt_or_eq with h | h
      · exact hs2.trans (hO (m + 1 + k) m t c (by omega) ht hc')
      · rw [h, show (m:ℤ) + 1 + -1 = m by ring] at ht; rwa [G.time_eq ht hc']
    · have ht := (hc k t).1 ht
      rcases (not_lt.1 hk).lt_or_eq with h | h
      · exact (hO (m + 1) (m + 1 + k) a t (by omega) hab ht).trans hs1
      · rw [← h, add_zero] at ht; rwa [G.time_eq ht hab]
    · exact ⟨b, by show deck ((m + 1 : ℕ) : ℤ) (e.tipLog b) = w; rw [hw]; push_cast; rfl⟩

end IGBlueprint.Lib.N56_6Fin
