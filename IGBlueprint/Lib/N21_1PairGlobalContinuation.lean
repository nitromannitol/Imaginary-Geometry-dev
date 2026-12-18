import IGBlueprint.Lib.N21_1PairLocalContinuation

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N21_1Pair

/-- Equality of the driver and all labelled angles determines the cut word. -/
theorem cutWord_eq_of_state_eq {R S : Radial} {a : CircleWord} {t : ℝ≥0}
    (hw : R.W t=S.W t) (hv : ∀ i, R.V i t=S.V i t) : R.atCut a t=S.atCut a t := by
  unfold Radial.atCut
  rw [hw]
  have he : (fun i : a.Idx => (R.V i.val t,a.ρ i,a.turns i)) =
      fun i : a.Idx => (S.V i.val t,a.ρ i,a.turns i) := by
    funext i
    rw [hv]
  rw [he]

/-- Agreement at a strictly positive common time determines agreement
through every later time of the common lifetime. Every later common
state has at most one contact group, by the strict angular span bound. -/
theorem radial_agreement_after_positive_cut_of_noise_eq {q μ : ℝ} {a : CircleWord} {R S : Radial} {B B' : Angle}
    (hs : R.solves q μ a B) (hs' : S.solves q μ a B')
    {s T : ℝ≥0} (hs₀ : 0 < s) (hsT : s ≤ T)
    (hT : (T:ℝ≥0∞) ≤ R.life) (hT' : (T:ℝ≥0∞) ≤ S.life)
    (hB : ∀ t ≤ T, B t=B' t)
    (hw : R.W s=S.W s) (hv : ∀ i, R.V i s=S.V i s) :
    ∀ t ∈ Icc s T, R.W t=S.W t ∧ ∀ i, R.V i t=S.V i t := by
  let f (t : ℝ≥0) := (R.W (s+t),fun i => R.V i (s+t))
  let g (t : ℝ≥0) := (S.W (s+t),fun i => S.V i (s+t))
  let T' := T-s
  have hf : Continuous f := (hs.1.1.comp (continuous_const.add continuous_id)).prodMk
    (continuous_pi fun i => (hs.1.2.1 i).comp (continuous_const.add continuous_id))
  have hg : Continuous g := (hs'.1.1.comp (continuous_const.add continuous_id)).prodMk
    (continuous_pi fun i => (hs'.1.2.1 i).comp (continuous_const.add continuous_id))
  have hfg : f 0=g 0 := by
    simp only [f,g,add_zero]
    exact Prod.ext hw (funext hv)
  have hlocal (b : ℝ≥0) (hb : b < T') (he : f b=g b) : ∃ d, b < d ∧ d ≤ T' ∧
      ∀ t ∈ Icc b d, f t=g t := by
    let u := s+b
    have hu₀ : 0 < u := hs₀.trans_le le_self_add
    have huT : u < T := by
      exact (add_lt_add_of_le_of_lt le_rfl hb).trans_eq (add_tsub_cancel_of_le hsT)
    have huR : (u:ℝ≥0∞) < R.life := (ENNReal.coe_lt_coe.2 huT).trans_le hT
    have huS : (u:ℝ≥0∞) < S.life := (ENNReal.coe_lt_coe.2 huT).trans_le hT'
    have hcut : R.atCut a u = S.atCut a u := cutWord_eq_of_state_eq
      (congrArg Prod.fst he) (fun i => congrArg (fun v => v.2 i) he)
    have hsR := radial_rest_solves hs huR.le
    have hsS := radial_rest_solves hs' huS.le
    rw [← hcut] at hsS
    have hordered := (hs.2 u huR.le).1
    have hkill : ¬ (R.atCut a u).killed := fun h => huR.ne ((hs.2 u huR.le).2.1.1 h)
    have hno := cutWord_no_opposite_contacts hs hu₀ huR.le
    let d := T-u
    have hd₀ : 0 < d := tsub_pos_of_lt huT
    have hdR : (d:ℝ≥0∞) ≤ (R.rest u).life := by
      apply (ENNReal.add_le_add_iff_left ENNReal.coe_ne_top).1
      change (u:ℝ≥0∞)+(d:ℝ≥0∞) ≤ (u:ℝ≥0∞)+(R.life-u)
      rw [← ENNReal.coe_add,add_tsub_cancel_of_le huT.le,add_tsub_cancel_of_le huR.le]
      exact hT
    have hdS : (d:ℝ≥0∞) ≤ (S.rest u).life := by
      apply (ENNReal.add_le_add_iff_left ENNReal.coe_ne_top).1
      change (u:ℝ≥0∞)+(d:ℝ≥0∞) ≤ (u:ℝ≥0∞)+(S.life-u)
      rw [← ENNReal.coe_add,add_tsub_cancel_of_le huT.le,add_tsub_cancel_of_le huS.le]
      exact hT'
    have hBcut (t : ℝ≥0) (ht : t ≤ d) : B (u+t)-B u=B' (u+t)-B' u := by
      rw [hB _ ((add_le_add (le_refl u) ht).trans_eq (add_tsub_cancel_of_le huT.le)),hB _ huT.le]
    obtain ⟨e,he₀,hed,heq⟩ := radial_local_agreement_no_opposite_of_noise_eq hsR hsS (by simp)
      hordered hkill hno hd₀ hdR hdS hBcut
    have hbd : b+e ≤ T' := by
      change b+e ≤ T-s
      apply (le_tsub_iff_right hsT).2
      calc
        _ = u+e := by dsimp [u]; ac_rfl
        _ ≤ u+d := add_le_add (le_refl _) hed
        _ = T := add_tsub_cancel_of_le huT.le
    refine ⟨b+e,lt_add_of_pos_right _ he₀,hbd,fun t ht => ?_⟩
    have ht' : t-b ≤ e := by
      have hh := tsub_le_tsub_right ht.2 b
      simpa only [add_tsub_cancel_left] using hh
    have hh := heq (t-b) ht'
    have htime : u+(t-b)=s+t := by dsimp [u]; rw [add_assoc,add_tsub_cancel_of_le ht.1]
    change (R.W (u+(t-b))=S.W (u+(t-b))) ∧ ∀ i, R.V i (u+(t-b))=S.V i (u+(t-b)) at hh
    rw [htime] at hh
    exact Prod.ext hh.1 (funext hh.2)
  intro t ht
  have hts : t-s ≤ T' := tsub_le_tsub_right ht.2 _
  have hh := agreement_of_local hf hg hfg hlocal (t-s) hts
  change (R.W (s+(t-s)),fun i => R.V i (s+(t-s))) = (S.W (s+(t-s)),fun i => S.V i (s+(t-s))) at hh
  rw [add_tsub_cancel_of_le ht.1] at hh
  exact ⟨congrArg Prod.fst hh,fun i => congrArg (fun v => v.2 i) hh⟩

theorem radial_agreement_after_positive_cut {q μ : ℝ} {a : CircleWord} {R S : Radial} {B : Angle}
    (hs : R.solves q μ a B) (hs' : S.solves q μ a B)
    {s T : ℝ≥0} (hs₀ : 0 < s) (hsT : s ≤ T)
    (hT : (T:ℝ≥0∞) ≤ R.life) (hT' : (T:ℝ≥0∞) ≤ S.life)
    (hw : R.W s=S.W s) (hv : ∀ i, R.V i s=S.V i s) :
    ∀ t ∈ Icc s T, R.W t=S.W t ∧ ∀ i, R.V i t=S.V i t :=
  radial_agreement_after_positive_cut_of_noise_eq hs hs' hs₀ hsT hT hT' (fun _ _ => rfl) hw hv

/-- Once the two solutions agree through a positive common interval,
their entire frozen paths and their lifetimes agree. A first killing
time is shared by the two solutions because the cut word is shared. -/
theorem radial_eq_of_local_agreement {q μ : ℝ} {a : CircleWord} {R S : Radial} {B : Angle}
    (hs : R.solves q μ a B) (hs' : S.solves q μ a B)
    {s : ℝ≥0} (hs₀ : 0 < s) (hsR : (s:ℝ≥0∞) ≤ R.life) (hsS : (s:ℝ≥0∞) ≤ S.life)
    (he : ∀ t ≤ s, R.W t=S.W t ∧ ∀ i, R.V i t=S.V i t) : R=S := by
  have hall (t : ℝ≥0) (htR : (t:ℝ≥0∞) ≤ R.life) (htS : (t:ℝ≥0∞) ≤ S.life) :
      R.W t=S.W t ∧ ∀ i, R.V i t=S.V i t := by
    by_cases ht : t ≤ s
    · exact he t ht
    · exact radial_agreement_after_positive_cut hs hs' hs₀ (le_of_not_ge ht) htR htS
        (he s le_rfl).1 (he s le_rfl).2 t ⟨le_of_not_ge ht,le_rfl⟩
  have hl₁ (h : R.life < S.life) : False := by
    have hfin := ne_top_of_lt h
    let t := R.life.toNNReal
    have ht : (t:ℝ≥0∞)=R.life := ENNReal.coe_toNNReal hfin
    have hts : (t:ℝ≥0∞) ≤ S.life := ht.le.trans h.le
    have hh := hall t ht.le hts
    have hcut := cutWord_eq_of_state_eq (a := a) hh.1 hh.2
    have hk := (hs.2 t ht.le).2.1.2 ht
    rw [hcut] at hk
    exact h.ne (ht.symm.trans ((hs'.2 t hts).2.1.1 hk))
  have hl₂ (h : S.life < R.life) : False := by
    have hfin := ne_top_of_lt h
    let t := S.life.toNNReal
    have ht : (t:ℝ≥0∞)=S.life := ENNReal.coe_toNNReal hfin
    have htr : (t:ℝ≥0∞) ≤ R.life := ht.le.trans h.le
    have hh := hall t htr ht.le
    have hcut := cutWord_eq_of_state_eq (a := a) hh.1 hh.2
    have hk := (hs'.2 t ht.le).2.1.2 ht
    rw [← hcut] at hk
    exact h.ne (ht.symm.trans ((hs.2 t htr).2.1.1 hk))
  have hl : R.life=S.life := le_antisymm (le_of_not_gt hl₂) (le_of_not_gt hl₁)
  have hfull (t : ℝ≥0) : R.W t=S.W t ∧ ∀ i, R.V i t=S.V i t := by
    by_cases ht : (t:ℝ≥0∞) ≤ R.life
    · exact hall t ht (hl ▸ ht)
    · have htr : R.life ≤ (t:ℝ≥0∞) := le_of_not_ge ht
      have hts : S.life ≤ (t:ℝ≥0∞) := hl ▸ htr
      have hfin := ne_top_of_le_ne_top ENNReal.coe_ne_top htr
      have hfin' := ne_top_of_le_ne_top ENNReal.coe_ne_top hts
      have hco := ENNReal.coe_toNNReal hfin
      have hh := hall R.life.toNNReal hco.le (hco.le.trans hl.le)
      obtain ⟨hW,hV⟩ := hs.1.2.2.2 t htr
      obtain ⟨hW',hV'⟩ := hs'.1.2.2.2 t hts
      rw [hW,hW',← hl]
      exact ⟨hh.1,fun i => by rw [hV i,hV' i,← hl]; exact hh.2 i⟩
  have hW : R.W=S.W := funext fun t => (hfull t).1
  have hV : R.V=S.V := funext fun i => funext fun t => (hfull t).2 i
  cases R; cases S; simp_all

end IGBlueprint.Lib.N21_1Pair
