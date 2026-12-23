import IGBlueprint.Lib.N37_4FinBnk
import IGBlueprint.Lib.N37_4FinOut

/-!
# Node 37.4: the cover map on the two banks of a fresh tip

`log_side`: along each bank the cover map differs from the tip line by a constant. `Bks`: the times along the right and the left bank
as functions of the real points of the cover. `exists_banks`: they exist, and they start at the last contact.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1 RadSew IGBlueprint.Lib.N23_1Fin IGBlueprint.Lib.N28_1Fin IGBlueprint.Lib.N29_6Fin
  IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin
open IGBlueprint.Lib.N29_7Fin (Fine Psi Vis Psi_cont exp_Psi inv_exp Psi_tip Psi_period vis_val)

variable {e : PlaneRay} {T s₀ t₀ : ℝ}

theorem cexp_cpt (θ : ℝ) : pt (Complex.exp (Complex.I * (θ : ℂ))) = cpt θ := by unfold cpt cis; rw [mul_comm]

theorem vis_real {θ : ℝ} {w : ℂ} (h : e.inv T (cpt θ) = pt w) (hw : w ≠ 0) : Vis e T (θ : ℂ) :=
  ⟨by simp, by rw [cexp_cpt, h]; exact fun h' => hw (OnePoint.coe_injective h')⟩

/-- The real point of the cover at a position of a bank. -/
def ypt (e : PlaneRay) (T : ℝ) (s : Side) (x : ℝ) : ℝ := off e T s x - e.U T

theorem cont_ypt (s : Side) : Continuous (ypt e T s) := by unfold ypt off; fun_prop

theorem psi_real (hg : e.generated) {θ : ℝ} (h : Vis e T (θ : ℂ)) : ContinuousAt (fun y : ℝ => Psi e T (y : ℂ)) θ :=
  ((Psi_cont hg h).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨Complex.continuous_ofReal.tendsto θ,
    Eventually.of_forall fun y => show (0 : ℝ) ≤ ((y : ℂ)).im by simp⟩) :)

/-- **The cover map along a bank.** -/
theorem log_side (h : Fine e) {s : Side} {g : ℝ → ℝ} (hB : Bank e T (face e T s) g) (hc : ContinuousOn g (Ioo 0 1))
    (ht : Tendsto g (𝓝[<] 1) (𝓝 T)) : ∀ x ∈ Ioo (0 : ℝ) 1, Vis e T (ypt e T s x : ℂ) ∧
      Psi e T (ypt e T s x : ℂ) = e.tipLog (g x) + (Psi e T (ypt e T s 1 : ℂ) - e.tipLog T) := by
  have hvis : ∀ x ∈ Ioo (0 : ℝ) 1, Vis e T (ypt e T s x : ℂ) := fun x hx => vis_real (hB.val x hx) (h.ne _)
  have hvis1 : Vis e T (ypt e T s 1 : ℂ) := vis_real (face_one h.gen T s) (h.ne _)
  have hexp : ∀ x ∈ Ioo (0 : ℝ) 1, Complex.exp (Psi e T (ypt e T s x : ℂ)) = Complex.exp (e.tipLog (g x)) := fun x hx => by
    rw [h.exp]; exact exp_Psi h.gen (hvis x hx) (by rw [cexp_cpt]; exact hB.val x hx)
  have hcP : ContinuousOn (fun x => Psi e T (ypt e T s x : ℂ)) (Ioo 0 1) := fun x hx =>
    ((psi_real h.gen (hvis x hx)).comp (cont_ypt s).continuousAt).continuousWithinAt
  have hcF : ContinuousOn (fun x => e.tipLog (g x)) (Ioo 0 1) := h.cont.comp_continuousOn hc
  have hm : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  set k := Psi e T (ypt e T s (1 / 2) : ℂ) - e.tipLog (g (1 / 2)) with hk
  have hk1 : Complex.exp k = 1 := by rw [hk, Complex.exp_sub, hexp _ hm, div_self (Complex.exp_ne_zero _)]
  have hconst : ∀ x ∈ Ioo (0 : ℝ) 1, Psi e T (ypt e T s x : ℂ) = e.tipLog (g x) + k := by
    have : PreconnectedSpace (Ioo (0 : ℝ) 1) := isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioo
    intro x hx
    exact congrFun (Complex.isCoveringMap_exp.eq_of_comp_eq (A := Ioo (0:ℝ) 1) (g₁ := fun x => Psi e T (ypt e T s x : ℂ))
      (g₂ := fun x => e.tipLog (g x) + k)
      (continuousOn_iff_continuous_domRestrict.1 hcP) ((continuousOn_iff_continuous_domRestrict.1 hcF).add continuous_const)
      (funext fun r => Subtype.ext (by
        show Complex.exp (Psi e T (ypt e T s r : ℂ)) = Complex.exp (e.tipLog (g r) + k)
        rw [Complex.exp_add, hk1, mul_one, hexp r r.2])) ⟨1 / 2, hm⟩ (by show _ = _ + k; rw [hk]; ring)) ⟨x, hx⟩
  have h1 : Tendsto (fun x => Psi e T (ypt e T s x : ℂ)) (𝓝[<] 1) (𝓝 (Psi e T (ypt e T s 1 : ℂ))) :=
    ((psi_real h.gen hvis1).comp (cont_ypt s).continuousAt).tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun x => e.tipLog (g x) + k) (𝓝[<] 1) (𝓝 (e.tipLog T + k)) :=
    ((h.cont.tendsto T).comp ht).add_const k
  have h3 := tendsto_nhds_unique h1 (h2.congr' (by filter_upwards [Ioo_mem_nhdsLT one_pos] with x hx using (hconst x hx).symm))
  exact fun x hx => ⟨hvis x hx, by rw [hconst x hx, h3]; ring⟩

/-- The banks of the tip at the time `T`: `v` is the force, `R` and `L` are the times along the right and the left bank. -/
structure Bks (e : PlaneRay) (T s₀ t₀ v : ℝ) (R L : ℝ → ℝ) : Prop where
  v1 : -e.U T < v
  v2 : v < -e.U T + 2 * π
  Rm : StrictAntiOn R (Ioo (-e.U T) v)
  Rc : ContinuousOn R (Ioo (-e.U T) v)
  Ri : R '' Ioo (-e.U T) v = {r | (0 < t₀ → lt t₀ < r) ∧ r < T}
  Rv : ∀ y ∈ Ioo (-e.U T) v, Vis e T (y : ℂ) ∧ Psi e T (y : ℂ) = e.tipLog (R y)
  Rl : ∀ y ∈ Ioo (-e.U T) v, ∀ r, R y < r → r ≤ T → e.η r ≠ e.η (R y)
  Lm : StrictMonoOn L (Ioo v (-e.U T + 2 * π))
  Lc : ContinuousOn L (Ioo v (-e.U T + 2 * π))
  Li : L '' Ioo v (-e.U T + 2 * π) = {r | (0 < s₀ → lt s₀ < r) ∧ r < T}
  Lv : ∀ y ∈ Ioo v (-e.U T + 2 * π), Vis e T (y : ℂ) ∧ Psi e T (y : ℂ) = deck (-1) (e.tipLog (L y))
  Ll : ∀ y ∈ Ioo v (-e.U T + 2 * π), ∀ r, L y < r → r ≤ T → e.η r ≠ e.η (L y)
  f0 : s₀ = 0 → e.inv T (cpt v) = pt 0
  f1 : 0 < s₀ → Vis e T (v : ℂ) ∧ Psi e T (v : ℂ) = deck (-1) (e.tipLog (lt s₀))
  vX : v = -e.U T + (2 * π - e.X T)

theorem deck_ne (z : ℂ) : deck 1 z ≠ z := fun h => by
  have h1 : (fullTurn : ℂ) * ((1 : ℤ) : ℂ) * Complex.I = 0 := by unfold deck at h; exact add_eq_left.1 h
  have h2 : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity
  simp [h2.ne'] at h1

theorem deck_neg_iff {z w : ℂ} : deck (-1) z = w ↔ z = deck 1 w := by
  unfold deck; push_cast
  constructor <;> intro h
  · rw [← h]; ring
  · rw [h]; ring

theorem exists_banks (h : Ln e) (hf : ∀ u < T, e.η u ≠ e.η T) (La : Lst e T s₀ t₀) : ∃ v R L, Bks e T s₀ t₀ v R L := by
  have hF := h.fine
  have hG := hF.good
  have hX := fresh_X hG hf
  have hη : ∀ {a b : ℝ}, e.tipLog a = deck 1 (e.tipLog b) → e.η a = e.η b ∧ a ≠ b := fun {a b} hab => by
    refine ⟨by rw [← hF.exp a, ← hF.exp b, hab]; exact N29_5Fin.exp_deck 1 _, fun hh => ?_⟩
    rw [hh] at hab; exact deck_ne _ hab.symm
  choose g hB using fun s => exists_bank hG (long_of_mem hX s)
  -- the lower ends
  have key : ∃ Dn : Side → Set ℝ, (∀ s, OrdConnected (Dn s)) ∧ (∀ s, ∀ x ∈ Ioo (0 : ℝ) 1, g s x ∈ Dn s) ∧
      (∀ s, ∀ r ∈ Dn s, ∃ x ∈ Ioo (0 : ℝ) 1, g s x < r) ∧ (∀ s, InjOn e.η (Dn s)) ∧ (∀ s, ∀ r ∈ Dn s, r < T) ∧
      ((Reps e T = ∅ ∧ ∀ s, Dn s = Iio T) ∨ ∃ a : Side → ℝ, (∀ s, Dn s = Ioo (a s) T) ∧ (∀ s, a s ≤ max (a .left) (a .right)) ∧
        IsGreatest (Reps e T) (max (a .left) (a .right)) ∧ (∀ s, ∀ ε > 0, ∃ x ∈ Ioo (0 : ℝ) 1, g s x < a s + ε) ∧ ∀ s, a s < T) := by
    have hrT : ∀ s, ∀ x ∈ Ioo (0 : ℝ) 1, g s x < T := fun s x hx => by
      obtain ⟨y, hy, hy1⟩ := exists_between hx.2
      exact ((hB s).mono hx ⟨hx.1.trans hy, hy1⟩ hy).trans_le ((hB s).le y ⟨hx.1.trans hy, hy1⟩)
    rcases bank_lows hG hf g hB with ⟨hR, hl⟩ | ⟨v, u, s, hv, hu, ⟨h1, h2⟩, h3, h4⟩
    · refine ⟨fun _ => Iio T, fun _ => ordConnected_Iio, fun s x hx => hrT s x hx, fun s r _ => hl s r, fun _ => ?_, fun _ r hr => hr,
        Or.inl ⟨hR, fun _ => rfl⟩⟩
      intro b hb c hc he
      rcases lt_trichotomy b c with h1 | h1 | h1
      · exact absurd (show c ∈ Reps e T from ⟨hc, b, h1, he⟩) (by rw [hR]; exact notMem_empty _)
      · exact h1
      · exact absurd (show b ∈ Reps e T from ⟨hb, c, h1, he.symm⟩) (by rw [hR]; exact notMem_empty _)
    · have huv : u < v := hu.1.1
      have hvT : v < T := hv.1.1
      have hrep : ∀ b c : ℝ, b < c → c < T → e.η b = e.η c → c ≤ v := fun b c hbc hc he => hv.2 ⟨hc, b, hbc, he⟩
      have ju : InjOn e.η (Ioo u T) := by
        have key : ∀ b c : ℝ, u < b → b < c → c < T → e.η b = e.η c → False := fun b c hb hbc hc he => by
          rcases (hrep b c hbc hc he).lt_or_eq with h5 | h5
          · exact hbc.ne (injOn_loop hG hu ⟨hb.le, hbc.trans h5⟩ ⟨(hb.trans hbc).le, h5⟩ he)
          · subst h5; exact absurd (hu.2 ⟨hbc, he⟩) (not_le.2 hb)
        intro b hb c hc he
        rcases lt_trichotomy b c with h1 | h1 | h1
        · exact (key b c hb.1 h1 hc.2 he).elim
        · exact h1
        · exact (key c b hc.1 h1 hb.2 he.symm).elim
      have hs : ∀ s', s' = s ∨ s' = s.opp := fun s' => by cases s <;> cases s' <;> simp [Side.opp]
      have hso : s.opp ≠ s := by cases s <;> simp [Side.opp]
      set a : Side → ℝ := fun s' => if s' = s then u else v with ha
      have as : a s = u := by simp [ha]
      have ao : a s.opp = v := by simp [ha, hso]
      have hmax : max (a .left) (a .right) = v := by
        cases s
        · rw [show a .left = u from as, show a .right = v from ao, max_eq_right huv.le]
        · rw [show a .right = u from as, show a .left = v from ao, max_eq_left huv.le]
      have hlow : ∀ s', (∀ x ∈ Ioo (0 : ℝ) 1, a s' < g s' x) ∧ ∀ ε > 0, ∃ x ∈ Ioo (0 : ℝ) 1, g s' x < a s' + ε := fun s' => by
        rcases hs s' with rfl | rfl
        · rw [as]; exact ⟨h1, h2⟩
        · rw [ao]; exact ⟨h3, h4⟩
      have hav : ∀ s', u ≤ a s' ∧ a s' ≤ v := fun s' => by
        rcases hs s' with rfl | rfl
        · rw [as]; exact ⟨le_rfl, huv.le⟩
        · rw [ao]; exact ⟨huv.le, le_rfl⟩
      refine ⟨fun s' => Ioo (a s') T, fun _ => ordConnected_Ioo, fun s' x hx => ⟨(hlow s').1 x hx, hrT s' x hx⟩, fun s' r hr => ?_,
        fun s' => ju.mono (Ioo_subset_Ioo_left (hav s').1), fun _ r hr => hr.2,
        Or.inr ⟨a, fun _ => rfl, fun s' => by rw [hmax]; exact (hav s').2, by rw [hmax]; exact hv, fun s' => (hlow s').2,
          fun s' => (hav s').2.trans_lt hvT⟩⟩
      obtain ⟨x, hx, hxr⟩ := (hlow s').2 (r - a s') (sub_pos.2 hr.1)
      exact ⟨x, hx, by linarith⟩
  obtain ⟨Dn, k1, k2, k3, k4, k5, k6⟩ := key
  have hon := fun s => times_onto hG hf (hB s) (k1 s) (k2 s) (k3 s) (k4 s) (k5 s)
  have hlog := fun s => log_side hF (hB s) (hon s).1 (hon s).2.2
  have y1R : ypt e T .right 1 = -e.U T := by unfold ypt off; simp [Side.select]
  have y1L : ypt e T .left 1 = -e.U T + 2 * π := by unfold ypt off; simp [Side.select]; ring
  have lR : ∀ x ∈ Ioo (0 : ℝ) 1, Psi e T (ypt e T .right x : ℂ) = e.tipLog (g .right x) := fun x hx => by
    rw [(hlog .right x hx).2, y1R, Psi_tip, sub_self, add_zero]
  have lL : ∀ x ∈ Ioo (0 : ℝ) 1, Psi e T (ypt e T .left x : ℂ) = deck (-1) (e.tipLog (g .left x)) := fun x hx => by
    have e1 : ((-e.U T + 2 * π : ℝ) : ℂ) = ((-e.U T : ℝ) : ℂ) + 2 * π * ((1 : ℤ) : ℂ) := by push_cast; ring
    rw [(hlog .left x hx).2, y1L, e1, Psi_period, Psi_tip]
    unfold deck fullTurn; push_cast; ring
  have pv : ∀ s, ypt e T s 0 = -e.U T + (2 * π - e.X T) := fun s => by unfold ypt off; ring
  have lvl : ∀ s₁ ∈ Ioo (0 : ℝ) 1, ∀ t₁ ∈ Ioo (0 : ℝ) 1, lineArc e.tipLog s₁ = lineArc (deck 1 ∘ e.tipLog) t₁ ↔
      e.tipLog (lt s₁) = deck 1 (e.tipLog (lt t₁)) := fun s₁ h1 t₁ h2 => by
    rw [lineArc_mid h1, lineArc_mid h2, pk_injective.eq_iff]; rfl
  have hst : 0 < s₀ ↔ 0 < t₀ := by
    have h1 := La.zero_iff h
    constructor <;> intro h2 <;> by_contra! h3
    · exact h2.ne' (h1.2 (le_antisymm h3 La.t0.1))
    · exact h2.ne' (h1.1 (le_antisymm h3 La.s0.1))
  -- a contact is a repeat
  have hrep : ∀ s₁ ∈ Ioo (0 : ℝ) 1, ∀ t₁ ∈ Ioo (0 : ℝ) 1, lt s₁ ≤ T → lt t₁ ≤ T → e.tipLog (lt s₁) = deck 1 (e.tipLog (lt t₁)) →
      max (lt s₁) (lt t₁) ∈ Reps e T := fun s₁ h1 t₁ h2 h3 h4 h5 => by
    obtain ⟨h6, h7⟩ := hη h5
    rcases lt_or_gt_of_ne h7 with h8 | h8
    · rw [max_eq_right h8.le]
      exact ⟨h4.lt_of_ne fun h9 => hf _ (h8.trans_le h4) (by rw [h6, h9]), _, h8, h6⟩
    · rw [max_eq_left h8.le]
      exact ⟨h3.lt_of_ne fun h9 => hf _ (h8.trans_le h3) (by rw [← h6, h9]), _, h8, h6.symm⟩
  have ends : (∀ r, r ∈ Dn .right ↔ (0 < t₀ → lt t₀ < r) ∧ r < T) ∧ (∀ r, r ∈ Dn .left ↔ (0 < s₀ → lt s₀ < r) ∧ r < T) ∧
      (s₀ = 0 → face e T .left 0 = pt 0) ∧ (0 < s₀ → Vis e T (ypt e T .left 0 : ℂ) ∧ Psi e T (ypt e T .left 0 : ℂ) = deck (-1) (e.tipLog (lt s₀))) := by
    rcases k6 with ⟨hR, hD⟩ | ⟨a, hD, ha1, ha2, ha3, ha4⟩
    · have hs0 : ¬ 0 < s₀ := fun h0 => by
        have h1 := hrep s₀ ⟨h0, La.s0.2⟩ t₀ ⟨hst.1 h0, La.t0.2⟩ (La.st h0) (La.tt (hst.1 h0))
          ((lvl _ ⟨h0, La.s0.2⟩ _ ⟨hst.1 h0, La.t0.2⟩).1 La.hit)
        rw [hR] at h1; exact h1
      refine ⟨fun r => ?_, fun r => ?_, fun _ => ?_, fun h0 => (hs0 h0).elim⟩
      · rw [hD]; exact ⟨fun h1 => ⟨fun h2 => (hs0 (hst.2 h2)).elim, h1⟩, fun h1 => h1.2⟩
      · rw [hD]; exact ⟨fun h1 => ⟨fun h2 => (hs0 h2).elim, h1⟩, fun h1 => h1.2⟩
      · rcases bank_start hG (continuous_face hG.gen T .left) (hB .left) with h1 | ⟨a, h1, -, -⟩
        · exact h1.2
        · obtain ⟨x, hx, hxa⟩ := k3 .left (min a (T - 1)) (by rw [hD]; exact (min_le_right _ _).trans_lt (sub_one_lt T))
          exact absurd (h1 x hx) (not_lt.2 (hxa.le.trans (min_le_left _ _)))
    · have hlow : ∀ s, ∀ x ∈ Ioo (0 : ℝ) 1, a s < g s x := fun s x hx => by have := k2 s x hx; rw [hD] at this; exact this.1
      have hst0 : ∀ s, face e T s 0 = pt (e.η (a s)) := fun s => by
        rcases bank_start hG (continuous_face hG.gen T s) (hB s) with h1 | ⟨a', h1, h2, h3⟩
        · obtain ⟨x, hx, hxa⟩ := h1.1 (a s)
          exact absurd (hlow s x hx) (not_lt.2 hxa.le)
        · have : a' = a s := by
            refine le_antisymm ?_ ?_ <;> by_contra! hlt
            · obtain ⟨x, hx, h4⟩ := ha3 s (a' - a s) (sub_pos.2 hlt); linarith [h1 x hx]
            · obtain ⟨x, hx, h4⟩ := h2 (a s - a') (sub_pos.2 hlt); linarith [hlow s x hx]
          rw [h3, this]
      have hlim : ∀ s, Tendsto (g s) (𝓝[>] 0) (𝓝 (a s)) := fun s => by
        refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
        · filter_upwards [Ioo_mem_nhdsGT one_pos] with x hx using hc.trans (hlow s x hx)
        · obtain ⟨x, hx, h4⟩ := ha3 s (c - a s) (sub_pos.2 hc)
          filter_upwards [Ioo_mem_nhdsGT hx.1] with y hy
          exact ((hB s).mono ⟨hy.1, hy.2.trans hx.2⟩ hx hy.2).trans (by linarith)
      have hvis : ∀ s, Vis e T (ypt e T s 0 : ℂ) := fun s => vis_real (hst0 s) (hF.ne _)
      have hP : ∀ s, Tendsto (fun x => Psi e T (ypt e T s x : ℂ)) (𝓝[>] 0) (𝓝 (Psi e T (ypt e T s 0 : ℂ))) := fun s =>
        ((psi_real hF.gen (hvis s)).comp (cont_ypt s).continuousAt).tendsto.mono_left nhdsWithin_le_nhds
      have eR : Psi e T (ypt e T .right 0 : ℂ) = e.tipLog (a .right) := by
        refine tendsto_nhds_unique (hP .right) (((hF.cont.tendsto _).comp (hlim .right)).congr' ?_)
        filter_upwards [Ioo_mem_nhdsGT one_pos] with x hx using (lR x hx).symm
      have eL : Psi e T (ypt e T .left 0 : ℂ) = deck (-1) (e.tipLog (a .left)) := by
        refine tendsto_nhds_unique (hP .left) ((((show Continuous (deck (-1)) by unfold deck; fun_prop).comp hF.cont).tendsto _ |>.comp (hlim .left)).congr' ?_)
        filter_upwards [Ioo_mem_nhdsGT one_pos] with x hx using (lL x hx).symm
      have hcon : e.tipLog (a .left) = deck 1 (e.tipLog (a .right)) := deck_neg_iff.1 (by rw [← eL, ← eR, pv, pv])
      obtain ⟨sl, hsl, esl⟩ := N29_5Fin.exists_lt (a .left)
      obtain ⟨tr, htr, etr⟩ := N29_5Fin.exists_lt (a .right)
      obtain ⟨m1, m2⟩ := La.max sl hsl tr htr (by rw [esl]; exact (ha4 _).le) (by rw [etr]; exact (ha4 _).le)
        ((lvl _ hsl _ htr).2 (by rw [esl, etr]; exact hcon))
      have hs0 : 0 < s₀ := hsl.1.trans_le m1
      have ht0 : 0 < t₀ := htr.1.trans_le m2
      have hsI : s₀ ∈ Ioo (0 : ℝ) 1 := ⟨hs0, La.s0.2⟩
      have htI : t₀ ∈ Ioo (0 : ℝ) 1 := ⟨ht0, La.t0.2⟩
      have h0 := (lvl _ hsI _ htI).1 La.hit
      have h1 := ha2.2 (hrep _ hsI _ htI (La.st hs0) (La.tt ht0) h0)
      have n1 : a .left ≤ lt s₀ := by rw [← esl]; exact (lt_le_iff hsl hsI).2 m1
      have n2 : a .right ≤ lt t₀ := by rw [← etr]; exact (lt_le_iff htr htI).2 m2
      have hinj := hF.line.inj
      have hdi : ∀ {z w : ℂ}, deck 1 z = deck 1 w → z = w := fun {z w} h => by unfold deck at h; exact add_right_cancel h
      have both : lt s₀ = a .left ∧ lt t₀ = a .right := by
        rcases le_total (a .left) (a .right) with h2 | h2
        · rw [max_eq_right h2] at h1
          have h3 : lt t₀ = a .right := le_antisymm ((le_max_right _ _).trans h1) n2
          exact ⟨hinj (by rw [h0, hcon, h3]), h3⟩
        · rw [max_eq_left h2] at h1
          have h3 : lt s₀ = a .left := le_antisymm ((le_max_left _ _).trans h1) n1
          exact ⟨h3, hinj (hdi (by rw [← h0, ← hcon, h3]))⟩
      refine ⟨fun r => ?_, fun r => ?_, fun h2 => absurd h2 hs0.ne', fun _ => ⟨hvis _, by rw [eL, both.1]⟩⟩
      · rw [hD, both.2]; exact ⟨fun h2 => ⟨fun _ => h2.1, h2.2⟩, fun h2 => ⟨h2.1 ht0, h2.2⟩⟩
      · rw [hD, both.1]; exact ⟨fun h2 => ⟨fun _ => h2.1, h2.2⟩, fun h2 => ⟨h2.1 hs0, h2.2⟩⟩
  obtain ⟨c1, c2, c3, c4⟩ := ends
  have hX1 := hX.1
  have hX2 : 0 < 2 * π - e.X T := by linarith [hX.2]
  set v := -e.U T + (2 * π - e.X T) with hv
  set xR : ℝ → ℝ := fun y => 1 - (y + e.U T) / (2 * π - e.X T) with hxR
  set xL : ℝ → ℝ := fun y => (y - v) / e.X T with hxL
  have yR : ∀ y, ypt e T .right (xR y) = y := fun y => by
    unfold ypt off; rw [show Side.right.select 0 (2 * π) = 2 * π by simp [Side.select]]; simp only [hxR]; field_simp; ring
  have yL : ∀ y, ypt e T .left (xL y) = y := fun y => by
    unfold ypt off; rw [show Side.left.select 0 (2 * π) = 0 by simp [Side.select]]; simp only [hxL, hv]; field_simp; ring
  have mR : ∀ {y}, y ∈ Ioo (-e.U T) v → xR y ∈ Ioo (0 : ℝ) 1 := fun {y} hy => by
    have h1 : 0 < (y + e.U T) / (2 * π - e.X T) := div_pos (by linarith [hy.1]) hX2
    have h2 : (y + e.U T) / (2 * π - e.X T) < 1 := (div_lt_one hX2).2 (by linarith [hy.2])
    exact ⟨by simp only [hxR]; linarith, by simp only [hxR]; linarith⟩
  have mL : ∀ {y}, y ∈ Ioo v (-e.U T + 2 * π) → xL y ∈ Ioo (0 : ℝ) 1 := fun {y} hy =>
    ⟨div_pos (by linarith [hy.1]) hX1, (div_lt_one hX1).2 (by linarith [hy.2])⟩
  have iR : xR '' Ioo (-e.U T) v = Ioo 0 1 := by
    refine Subset.antisymm (by rintro _ ⟨y, hy, rfl⟩; exact mR hy) fun x hx => ⟨-e.U T + (1 - x) * (2 * π - e.X T), ⟨?_, ?_⟩, ?_⟩
    · nlinarith [hx.2]
    · nlinarith [hx.1]
    · simp only [hxR]; field_simp; ring
  have iL : xL '' Ioo v (-e.U T + 2 * π) = Ioo 0 1 := by
    refine Subset.antisymm (by rintro _ ⟨y, hy, rfl⟩; exact mL hy) fun x hx => ⟨v + x * e.X T, ⟨?_, ?_⟩, ?_⟩
    · nlinarith [hx.1]
    · nlinarith [hx.2]
    · simp only [hxL]; field_simp; ring
  have hv0 : ∀ s, face e T s 0 = e.inv T (cpt v) := fun s => by show e.inv T (cpt (ypt e T s 0)) = _; rw [pv]
  refine ⟨v, fun y => g .right (xR y), fun y => g .left (xL y), ?_⟩
  exact {
    v1 := by linarith
    v2 := by linarith
    Rm := fun a ha b hb hab => (hB .right).mono (mR hb) (mR ha) (by
      simp only [hxR]; have := div_lt_div_of_pos_right (show a + e.U T < b + e.U T by linarith) hX2; linarith)
    Rc := (hon .right).1.comp (Continuous.continuousOn (by simp only [hxR]; fun_prop)) fun y hy => mR hy
    Ri := by
      have : (fun y => g .right (xR y)) '' Ioo (-e.U T) v = g .right '' (xR '' Ioo (-e.U T) v) := (image_image _ _ _).symm
      rw [this, iR, (hon .right).2.1]; ext r; exact c1 r
    Rv := fun y hy => by
      have h1 := (hlog .right _ (mR hy)).1
      have h2 := lR _ (mR hy)
      rw [yR] at h1 h2; exact ⟨h1, h2⟩
    Rl := fun y hy r h1 h2 => (hB .right).last _ (mR hy) r h1 h2
    Lm := fun a ha b hb hab => (hB .left).mono (mL ha) (mL hb) (div_lt_div_of_pos_right (by linarith) hX1)
    Lc := (hon .left).1.comp (Continuous.continuousOn (by simp only [hxL]; fun_prop)) fun y hy => mL hy
    Li := by
      have : (fun y => g .left (xL y)) '' Ioo v (-e.U T + 2 * π) = g .left '' (xL '' Ioo v (-e.U T + 2 * π)) := (image_image _ _ _).symm
      rw [this, iL, (hon .left).2.1]; ext r; exact c2 r
    Lv := fun y hy => by
      have h1 := (hlog .left _ (mL hy)).1
      have h2 := lL _ (mL hy)
      rw [yL] at h1 h2; exact ⟨h1, h2⟩
    Ll := fun y hy r h1 h2 => (hB .left).last _ (mL hy) r h1 h2
    f0 := fun h0 => (hv0 .left).symm.trans (c3 h0)
    f1 := fun h0 => by have := c4 h0; rwa [pv] at this
    vX := hv }

end IGBlueprint.Lib.N37_4Fin
