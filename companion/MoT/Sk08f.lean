import MoT.Sk08a
import MoT.Sk08e
import MoT.S08H
import MoT.S08IL
import MoT.S08K4
import MoT.S08L
import MoT.Sk06JoinD

/-!
# Section 8, join, part f: Corollary 8.2, chordal half (8l), from 8i, 8h, 8k4, 8b1, 8l1, 8l2, 8l3 and Theorem 6.3
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk08

open Anc6 Anc7 Anc8

/-! ## Gaps -/

theorem gap_order {F : Set ℝ≥0} {a b a' b' : ℝ≥0} (h : Lev.IsGap F a b) (h' : Lev.IsGap F a' b') : a < a' ↔ b < b' := by
  have key : ∀ {a b a' b' : ℝ≥0}, Lev.IsGap F a b → Lev.IsGap F a' b' → a < a' → b < b' := fun {a b a' b'} h h' hl => by
    by_contra! hn
    exact h.empty a' ⟨hl, h'.lt.trans_le hn⟩ h'.left
  refine ⟨key h h', fun hl => ?_⟩
  rcases lt_trichotomy a a' with h1 | rfl | h1
  · exact h1
  · exact absurd h.right (h'.empty b ⟨h.lt, hl⟩)
  · exact absurd (key h' h h1) hl.not_gt

theorem chordGap_zero {a : Stage} {T t : ℝ≥0} : chordGap a T t = 0 ↔ T - t ∈ zeros a := sub_eq_zero

theorem gap_to {a : Stage} {T b c : ℝ≥0} (h : Lev.IsGap {t | chordGap a T t = 0} b c) :
    c ≤ T ∧ Lev.IsGap (zeros a) (T - c) (T - b) := by
  have hc : c ≤ T := by
    by_contra! hn
    obtain ⟨t, h1, h2⟩ := exists_between (max_lt h.lt hn)
    refine h.empty t ⟨(le_max_left _ _).trans_lt h1, h2⟩ (chordGap_zero.2 ?_)
    have := chordGap_zero.1 h.right
    rwa [tsub_eq_zero_of_le hn.le, ← tsub_eq_zero_of_le ((le_max_right b T).trans h1.le)] at this
  refine ⟨hc, tsub_lt_tsub_left_of_le hc h.lt, chordGap_zero.1 h.right, chordGap_zero.1 h.left, fun v hv hvz => ?_⟩
  have hvT : v ≤ T := hv.2.le.trans tsub_le_self
  refine h.empty (T - v) ⟨?_, ?_⟩ (chordGap_zero.2 (by rwa [tsub_tsub_cancel_of_le hvT]))
  · exact lt_tsub_comm.1 hv.2
  · exact (tsub_lt_iff_tsub_lt hvT hc).2 hv.1

theorem gap_from {a : Stage} {T v₀ v₁ : ℝ≥0} (hT : v₁ ≤ T) (h : Lev.IsGap (zeros a) v₀ v₁) :
    Lev.IsGap {t | chordGap a T t = 0} (T - v₁) (T - v₀) := by
  have h0 : v₀ ≤ T := h.lt.le.trans hT
  refine ⟨tsub_lt_tsub_left_of_le hT h.lt, chordGap_zero.2 (by rw [tsub_tsub_cancel_of_le hT]; exact h.right),
    chordGap_zero.2 (by rw [tsub_tsub_cancel_of_le h0]; exact h.left), fun t ht hz => ?_⟩
  have htT : t ≤ T := ht.2.le.trans tsub_le_self
  exact h.empty (T - t) ⟨lt_tsub_comm.1 ht.2, (tsub_lt_iff_tsub_lt htT hT).2 ht.1⟩ (chordGap_zero.1 hz)

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- The gaps of the reversed exploration are the excursions of the chord. -/
def arcEquiv {R : Run .half Ω} {ω : Ω} {a : Stage} {T : ℝ≥0} (h0 : R.stop 0 ω = 0) (hs : ∀ t, R.sep t ω = chordGap a T t) :
    Gap R.sep R.stop ω ≃ ArcGap a T where
  toFun g := ⟨(T - g.1.2, T - g.1.1), (gap_to (by simpa only [hs] using g.2.1)).2, tsub_le_self⟩
  invFun g := ⟨(T - g.1.2, T - g.1.1), by simpa only [hs] using gap_from g.2.2 g.2.1, by rw [h0]; exact zero_le⟩
  left_inv g := by
    have hc := (gap_to (a := a) (T := T) (by simpa only [hs] using g.2.1)).1
    exact Subtype.ext (Prod.ext (tsub_tsub_cancel_of_le (g.2.1.lt.le.trans hc)) (tsub_tsub_cancel_of_le hc))
  right_inv g := Subtype.ext (Prod.ext (tsub_tsub_cancel_of_le (g.2.1.lt.le.trans g.2.2)) (tsub_tsub_cancel_of_le g.2.2))

theorem mid_mem {Ω : Type} {D : ℝ≥0 → Ω → ℝ} {S : ℕ → Ω → ℝ≥0} {ω : Ω} (g : Gap D S ω) : g.mid ∈ Ioo g.1.1 g.1.2 := by
  have h : (g.1.1 : ℝ) < g.1.2 := g.2.1.lt
  constructor
  · rw [← NNReal.coe_lt_coe]; simp only [Gap.mid, NNReal.coe_div, NNReal.coe_add, NNReal.coe_ofNat]; linarith
  · rw [← NNReal.coe_lt_coe]; simp only [Gap.mid, NNReal.coe_div, NNReal.coe_add, NNReal.coe_ofNat]; linarith

/-- The middle of the reversed gap, in forward time. -/
theorem arc_mid {R : Run .half Ω} {ω : Ω} {a : Stage} {T : ℝ≥0} (h0 : R.stop 0 ω = 0) (hs : ∀ t, R.sep t ω = chordGap a T t)
    (g : ArcGap a T) : ∃ v ∈ Ioo g.1.1 g.1.2, ((arcEquiv h0 hs).symm g).mid = T - v := by
  have hm := mid_mem ((arcEquiv h0 hs).symm g)
  set m := ((arcEquiv h0 hs).symm g).mid
  have h1 : T - g.1.2 < m := hm.1
  have h2 : m < T - g.1.1 := hm.2
  have hmT : m ≤ T := h2.le.trans tsub_le_self
  exact ⟨T - m, ⟨lt_tsub_comm.1 h2, (tsub_lt_iff_tsub_lt hmT g.2.2).2 h1⟩, (tsub_tsub_cancel_of_le hmT).symm⟩

/-! ## One sample point -/

/-- The conclusion of the chordal half of Corollary 8.2 at one sample point, for the sample `r`. -/
def ChordGood (γ w : ℝ) (a : Stage) (T : ℝ≥0) (hp : HField) (r : RawChain HField) (Λ : ℝ≥0) (e' : ArcGap a T → ℕ) : Prop :=
  Initial r Λ (range e') ∧
    (∀ g : ArcGap a T, ∃ F x y, ArcChart g F x y) ∧
    ∀ (F : ArcGap a T → ℂ → ℂ) (x y : ArcGap a T → ℝ → ℝ), (∀ g, ArcChart g (F g) (x g) (y g)) →
      let f := fun g => chartField γ hp (F g)
      SitsIn ArcGap.before (fun g => Bead.of γ (f g)) r e' ∧
      (∃ lam : ℝ≥0 → ℝ≥0, Continuous lam ∧ Antitone lam ∧ lam T = 0 ∧
        (∀ g : ArcGap a T, ∀ v ∈ Icc g.1.1 g.1.2, (lam v : ℝ) = lab r (e' g)) ∧ ∀ m, BackClock γ w f m lam) ∧
      ∀ g, bankTotal γ (f g) .left = qLen γ hp (Ioo g.p g.q) ∧
        ∀ s : ℝ, bankLen γ (f g) .left (Ioo 0 (Real.exp s)) = qLen γ hp (Ioo (y g s) g.q)

section Point

variable {γ w : ℝ} {R : Run .half Ω} {ω : Ω} {a : Stage} {T : ℝ≥0} {hp : HField}

/-- The bead of a component is the same in the exploration and in each strip chart of the excursion. -/
theorem arc_bead (h0 : R.stop 0 ω = 0) (hs : ∀ t, R.sep t ω = chordGap a T t)
    (hstrip : ∀ g : ArcGap a T, ∀ v ∈ Ioo g.1.1 g.1.2, ∃ F x y, ArcChart g F x y ∧ R.strip γ (T - v) ω = chg γ quantumStrip F hp)
    (hchart : ∀ g : ArcGap a T, ∀ F x y, ArcChart g F x y → ∀ F' x' y', ArcChart g F' x' y' →
      ∃ c : ℝ, ∀ z ∈ S, F' z = F (z + c))
    (g : ArcGap a T) {F : ℂ → ℂ} {x y : ℝ → ℝ} (hF : ArcChart g F x y) :
    Bead.of γ (chartField γ hp F) = Gap.bead γ (R.strip γ) ((arcEquiv h0 hs).symm g) := by
  obtain ⟨v, hv, e⟩ := arc_mid h0 hs g
  obtain ⟨F', x', y', hF', e'⟩ := hstrip g v hv
  obtain ⟨c, hc⟩ := hchart g F x y hF F' x' y' hF'
  unfold Gap.bead
  rw [e, e', S13C0.chg_congr hp (g := fun z => F (z + c)) hc, ← chg_slide γ c hF.conf, bead_slide]
  rfl

theorem chord_point (h0 : R.stop 0 ω = 0) (h1 : R.stop 1 ω = T) (hs : ∀ t, R.sep t ω = chordGap a T t)
    (hstrip : ∀ g : ArcGap a T, ∀ v ∈ Ioo g.1.1 g.1.2, ∃ F x y, ArcChart g F x y ∧ R.strip γ (T - v) ω = chg γ quantumStrip F hp)
    (hchart : ∀ g : ArcGap a T, (∃ F x y, ArcChart g F x y) ∧ ∀ F x y, ArcChart g F x y → ∀ F' x' y', ArcChart g F' x' y' →
      ∃ c : ℝ, ∀ z ∈ S, F' z = F (z + c))
    (hlen : ∀ (g : ArcGap a T) (F : ℂ → ℂ) (x y : ℝ → ℝ), ArcChart g F x y →
      QuantumZipper.IsVagueLimitOnR {0}ᶜ (lenSeq γ (chartField γ hp F)) (qLen γ (chartField γ hp F)) →
      bankTotal γ (chartField γ hp F) .left = qLen γ hp (Ioo g.p g.q) ∧
      ∀ s : ℝ, bankLen γ (chartField γ hp F) .left (Ioo 0 (Real.exp s)) = qLen γ hp (Ioo (y s) g.q))
    {r : RawChain HField}
    (hsize : ∀ i l f, r i = some (l, f) → ∀ f', Bead.of γ f' = Bead.of γ f → ∀ m : Anc6.Size, m.of γ f' = m.of γ f)
    (hlim : ∀ i l f, r i = some (l, f) → ∀ f', Bead.of γ f' = Bead.of γ f → QuantumZipper.IsVagueLimitOnR {0}ᶜ (lenSeq γ f') (qLen γ f'))
    {e : Gap R.sep R.stop ω → ℕ} (hsit : SitsIn Gap.before (Gap.bead γ (R.strip γ)) r e)
    (hinit : ∃ Λ : ℝ≥0, Initial r Λ (e '' {g | g.1.2 ≤ R.stop 1 ω}))
    {ℓ : ℝ≥0 → ℝ≥0} (hlab : ∀ g : Gap R.sep R.stop ω, (ℓ g.1.2 : ℝ) = lab r (e g))
    (hℓ : Continuous ℓ ∧ Monotone ℓ ∧ ℓ (R.stop 0 ω) = 0 ∧ (∀ g : Gap R.sep R.stop ω, ∀ t ∈ Icc g.1.1 g.1.2, ℓ t = ℓ g.1.2) ∧
      ∀ m, CountClock R.sep R.stop ω γ w (R.strip γ) m ℓ) :
    ∃ (Λ : ℝ≥0) (e' : ArcGap a T → ℕ), ChordGood γ w a T hp r Λ e' := by
  set φ := arcEquiv h0 hs
  obtain ⟨Λ, hΛ⟩ := hinit
  have hall : {g : Gap R.sep R.stop ω | g.1.2 ≤ R.stop 1 ω} = univ := eq_univ_of_forall fun g => by
    show g.1.2 ≤ _
    rw [h1]; exact (gap_to (a := a) (by simpa only [hs] using g.2.1)).1
  refine ⟨Λ, e ∘ φ.symm, ?_, fun g => (hchart g).1, fun F x y hF => ?_⟩
  · rw [φ.symm.surjective.range_comp, ← image_univ, ← hall]; exact hΛ
  intro f
  have hbead : ∀ g, Bead.of γ (f g) = Gap.bead γ (R.strip γ) (φ.symm g) := fun g =>
    arc_bead h0 hs hstrip (fun g => (hchart g).2) g (hF g)
  have hsz : ∀ g m, Size.of γ m (f g) = Size.of γ m (ofStrip γ (R.strip γ (φ.symm g).mid ω)) := fun g m => by
    obtain ⟨p, hp'⟩ := Option.isSome_iff_exists.1 (hsit.some (φ.symm g))
    have hf : fieldAt r (e (φ.symm g)) = p.2 := by simp [fieldAt, hp']
    have hm := hsit.mark_eq (φ.symm g)
    rw [hf] at hm
    rw [hsize _ p.1 p.2 hp' _ ((hbead g).trans hm) m, hsize _ p.1 p.2 hp' _ hm m]
  have hL : ∀ g, QuantumZipper.IsVagueLimitOnR {0}ᶜ (lenSeq γ (f g)) (qLen γ (f g)) := fun g => by
    obtain ⟨p, hp'⟩ := Option.isSome_iff_exists.1 (hsit.some (φ.symm g))
    have hf : fieldAt r (e (φ.symm g)) = p.2 := by simp [fieldAt, hp']
    have hm := hsit.mark_eq (φ.symm g)
    rw [hf] at hm
    exact hlim _ p.1 p.2 hp' _ ((hbead g).trans hm)
  refine ⟨⟨hsit.inj.comp φ.symm.injective, fun g => hsit.some _, fun g g' => ?_, fun g => (hbead g).trans (hsit.mark_eq _)⟩,
    ⟨fun v => ℓ (T - v), ?_, ?_, ?_, ?_, fun m => ?_⟩, fun g => hlen g _ _ _ (hF g) (hL g)⟩
  · rw [Function.comp_apply, Function.comp_apply, ← hsit.order]
    have h5 : T - g.1.2 < T - g'.1.2 ↔ g'.1.2 < g.1.2 := tsub_lt_tsub_iff_left_of_le g.2.2
    exact (gap_order g'.2.1 g.2.1).trans h5.symm
  · exact hℓ.1.comp (continuous_const.sub continuous_id)
  · exact fun v v' h => hℓ.2.1 (tsub_le_tsub_left h T)
  · show ℓ (T - T) = 0
    have := hℓ.2.2.1
    rw [h0] at this
    rw [tsub_self, this]
  · intro g v hv
    have h2 := hℓ.2.2.2.1 (φ.symm g) (T - v) ⟨tsub_le_tsub_left hv.2 T, tsub_le_tsub_left hv.1 T⟩
    show (ℓ (T - v) : ℝ) = _
    rw [h2]; exact hlab _
  · obtain ⟨hfin, hlim⟩ := hℓ.2.2.2.2 m
    refine ⟨fun ε hε => ?_, ?_⟩
    · refine ((hfin ε hε T).image φ).subset fun g hg => ⟨φ.symm g, ⟨tsub_le_self, ?_⟩, φ.apply_symm_apply g⟩
      rw [← hsz]; exact hg
    · have h3 : TendstoUniformlyOn (fun (ε : ℝ) t => ((largeBy R.sep R.stop ω γ (R.strip γ) m ε t).ncard : ℝ) / (tailOf γ w m ε).toReal)
          (fun t => (ℓ t : ℝ)) (𝓝[>] 0) (Icc 0 T) :=
        (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc).1 hlim.tendstoLocallyUniformlyOn
      have h4 := (h3.comp fun v : ℝ≥0 => T - v).mono (s' := Icc 0 T) fun v _ => ⟨zero_le, tsub_le_self⟩
      refine h4.congr (Eventually.of_forall fun ε v hv => ?_)
      show ((largeBy R.sep R.stop ω γ (R.strip γ) m ε (T - v)).ncard : ℝ) / _ = _
      congr 2
      refine Set.ncard_congr (fun g _ => φ g) (fun g hg => ?_) (fun g g' _ _ h => φ.injective h) fun g hg => ⟨φ.symm g, ⟨?_, ?_⟩, φ.apply_symm_apply g⟩
      · have hgT : g.1.2 ≤ T := hg.1.trans tsub_le_self
        refine ⟨?_, ?_⟩
        · show v ≤ T - g.1.2
          exact (le_tsub_iff_right hgT).2 (by rw [add_comm]; exact (le_tsub_iff_right hv.2).1 hg.1)
        · rw [hsz, φ.symm_apply_apply]; exact hg.2
      · exact tsub_le_tsub_left hg.1 T
      · rw [← hsz]; exact hg.2

end Point

/-- **8l, Corollary 8.2, chordal half** (`11-geometry.tex`, lines 422 to 426): the first half of `anc_8_2`, word for word. -/
theorem n8l {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) {P : Measure Ω}
    (a : Ω → Stage) (ℓ : Ω → ℝ≥0 → ℝ≥0) (h : Ω → HField) (E : ChordPair γ w P a ℓ h) (u : ℝ≥0) (ρ : Test hWin) (hu : 0 < u)
    (hρ : ∫ z, ρ z = 1) :
    let T : Ω → ℝ≥0 := fun ω => Lev.invR (ℓ ω) u
    let back : Ω → ℂ → ℂ := fun ω => QuantumZipper.fwdMapInv (a ω).realDriver (T ω)
    let hp : Ω → HField := fun ω => pinIn γ (back ω) ρ (h ω)
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (q : Ω' → Ω) (r : Ω' → RawChain HField)
      (Λ : Ω' → ℝ≥0) (e : ∀ ω', ArcGap (a (q ω')) (T (q ω')) → ℕ),
      MeasurePreserving q P' P ∧ HasLawOn P' r (thinRaw γ w) ∧
      IndepFun (fun ω' => chg γ hWin (back (q ω')) (hp (q ω'))) r P' ∧
      ∀ᵐ ω' ∂P', Initial (r ω') (Λ ω') (range (e ω')) ∧
        (∀ g : ArcGap (a (q ω')) (T (q ω')), ∃ F x y, ArcChart g F x y) ∧
        ∀ (F : ArcGap (a (q ω')) (T (q ω')) → ℂ → ℂ) (x y : ArcGap (a (q ω')) (T (q ω')) → ℝ → ℝ),
          (∀ g, ArcChart g (F g) (x g) (y g)) →
          let f := fun g => chartField γ (hp (q ω')) (F g)
          SitsIn ArcGap.before (fun g => Bead.of γ (f g)) (r ω') (e ω') ∧
          (∃ lam : ℝ≥0 → ℝ≥0, Continuous lam ∧ Antitone lam ∧ lam (T (q ω')) = 0 ∧
            (∀ g : ArcGap (a (q ω')) (T (q ω')), ∀ v ∈ Icc g.1.1 g.1.2, (lam v : ℝ) = lab (r ω') (e ω' g)) ∧
            ∀ m, BackClock γ w f m lam) ∧
          ∀ g, bankTotal γ (f g) .left = qLen γ (hp (q ω')) (Ioo g.p g.q) ∧
            ∀ s : ℝ, bankLen γ (f g) .left (Ioo 0 (Real.exp s)) = qLen γ (hp (q ω')) (Ioo (y g s) g.q) := by
  intro T back hp
  have hk0 : 0 < γ ^ 2 := by have := hγ.1; positivity
  have hk : γ ^ 2 < 4 := by nlinarith [hγ.1, hγ.2]
  have : IsProbabilityMeasure P := E.field.prob
  obtain ⟨R, G, L, hR⟩ := MoT.S08I.n8i hγ hw hw' E hu hρ
  have hchart : ∀ᵐ ω ∂P, ∀ (T : ℝ≥0) (g : ArcGap (a ω) T), (∃ F x y, ArcChart g F x y) ∧
      ∀ F x y, ArcChart g F x y → ∀ F' x' y', ArcChart g F' x' y' → ∃ c : ℝ, ∀ z ∈ S, F' z = F (z + c) := by
    have := ae_of_ae_map E.meas.aemeasurable (E.law ▸ n8b1 hk0 hk hw)
    refine this.mono fun ω H T g => ⟨(H T g).1, fun F x y hF F' x' y' hF' => ?_⟩
    obtain ⟨c, hc, -⟩ := ((H T g).2 F x y hF).2 F' x' y' hF'
    exact ⟨c, hc⟩
  have hfin : ∀ᵐ ω ∂P, ∀ j, (∑' g : Gap R.sep R.stop ω, if g.1.2 ≤ R.stop j ω then g.area γ (R.strip γ) else 0) < ⊤ := by
    filter_upwards [hR, (MoT.S08K4.component_areas hγ hw hw').1 a ℓ h E] with ω h1 h2 j
    obtain ⟨h0, -, hs, -, hstrip⟩ := h1
    set φ := arcEquiv h0 hs
    have h3 := h2 (-(chg γ hWin (back ω) (h ω) ρ)) (T ω) (fun g => R.strip γ (φ.symm g).mid ω) fun g => by
      obtain ⟨v, hv, e⟩ := arc_mid h0 hs g
      obtain ⟨F, x, y, hF, e'⟩ := hstrip g v hv
      exact ⟨F, x, y, hF, by rw [e, e']; rfl⟩
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun g => ?_) (lt_of_eq_of_lt (φ.symm.tsum_eq fun g => g.area γ (R.strip γ)).symm h3)
    split_ifs
    · exact le_rfl
    · exact zero_le
  obtain ⟨𝒪, h𝒪, X⟩ := MoT.S08H.exploration hγ hw G L hfin
  obtain ⟨ℓ', -, hℓ', ⟨Ω', mΩ', P', q, r, Λ, e, hq, hr, hind, hae⟩, -⟩ := MoT.Sk06.theorem_6_3 hγ hw hw' X
  have hsize : ∀ᵐ ω' ∂P', ∀ i l f, r ω' i = some (l, f) → ∀ f', Bead.of γ f' = Bead.of γ f →
      ∀ m : Anc6.Size, m.of γ f' = m.of γ f := ae_of_ae_map hr.1 (hr.2 ▸ MoT.S08L.sizes hγ hw hw')
  have hlim : ∀ᵐ ω' ∂P', ∀ i l f, r ω' i = some (l, f) → ∀ f', Bead.of γ f' = Bead.of γ f →
      QuantumZipper.IsVagueLimitOnR {0}ᶜ (lenSeq γ f') (qLen γ f') := ae_of_ae_map hr.1 (hr.2 ▸ MoT.S08L.bead_limit hγ hw')
  have hpt : ∀ᵐ ω' ∂P', ∃ (Λ : ℝ≥0) (e' : ArcGap (a (q ω')) (T (q ω')) → ℕ),
      ChordGood γ w (a (q ω')) (T (q ω')) (hp (q ω')) (r ω') Λ e' := by
    filter_upwards [hae, hsize, hlim, hq.quasiMeasurePreserving.ae hR, hq.quasiMeasurePreserving.ae hchart,
      hq.quasiMeasurePreserving.ae hℓ', hq.quasiMeasurePreserving.ae (MoT.S08L.real_interval hγ hw E)] with ω' h1 h2 hL h3 h4 h5 h6
    obtain ⟨h0, hS1, hs, -, hstrip⟩ := h3
    exact chord_point h0 hS1 hs hstrip (h4 (T (q ω'))) (h6 _ (T (q ω'))) h2 hL h1.1 (h1.2.2.1 1) h1.2.2.2.1 h5
  have hch : ∀ ω', ∃ (Λ : ℝ≥0) (e' : ArcGap (a (q ω')) (T (q ω')) → ℕ),
      (∃ Λ e', ChordGood γ w (a (q ω')) (T (q ω')) (hp (q ω')) (r ω') Λ e') →
        ChordGood γ w (a (q ω')) (T (q ω')) (hp (q ω')) (r ω') Λ e' := fun ω' => by
    by_cases H : ∃ Λ e', ChordGood γ w (a (q ω')) (T (q ω')) (hp (q ω')) (r ω') Λ e'
    · obtain ⟨Λ, e', h'⟩ := H
      exact ⟨Λ, e', fun _ => h'⟩
    · exact ⟨0, fun _ => 0, fun h' => absurd h' H⟩
  choose Λ' e' he' using hch
  refine ⟨Ω', mΩ', P', q, r, Λ', e', hq, hr, ?_, hpt.mono fun ω' h' => he' ω' h'⟩
  -- the field in the frame at time zero is observed at the initial zero
  have h1 : Measurable[(X.stop 0).measurableSpace.comap q] fun ω' => R.field 0 (q ω') :=
    fun B hB => ⟨_, meas_field_zero h𝒪 (X.stop 0) hB, rfl⟩
  have h2 : IndepFun (fun ω' => R.field 0 (q ω')) r P' :=
    (IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_left hind h1.comap_le)
  refine h2.congr ?_ (ae_eq_refl _)
  exact (hq.quasiMeasurePreserving.ae hR).mono fun ω' h' => h'.2.2.2.1

end MoT.Sk08
