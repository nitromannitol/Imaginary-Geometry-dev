import IGBlueprint.Lib.N65_1FinArmSmp
import IGBlueprint.Lib.N62_6FinFrm
import IGBlueprint.Lib.N3_2Enclosure

/-!
# Node 65.1, `ArmStep`: the line from a point between two visits runs along the chord

`pocket_ball`: a pocket whose base and arc are in a closed half-ball around a real point is in this half-ball. `Tie.catch`: if the chord `c` visits
both sides of `x` between the times `p₀` and `p`, and stays in a small half-ball around `x` until the time `p'`, then the curve `D` from `x` runs along `c`
from the time `p` to the time `p'`, and it stays in the half-ball until then.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N65_1Fin.ArmS

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_6Fin
open IGBlueprint.Lib.N5_3Fin (Good contacts contact_order height_base left_contacts height_abs)
open IGBlueprint.Lib.N3_2 (heightOf)

variable {c D : Curve} {x r R : ℝ}

theorem hdat_ne {p : Sph} (h : p ∈ pt '' hdat x r) : p ≠ pole := by
  rintro rfl; obtain ⟨z, -, hz⟩ := h; exact OnePoint.coe_ne_infty z hz

theorem hdat_real {y : ℝ} (h : realPt y ∈ pt '' hdat x r) : |y - x| ≤ r := by
  obtain ⟨z, hz, e⟩ := h
  have : z = (y:ℂ) := OnePoint.coe_injective e
  subst this
  have h2 := hz.2
  rwa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h2

theorem real_hdat {y : ℝ} (h : |y - x| ≤ r) : realPt y ∈ pt '' hdat x r :=
  ⟨y, ⟨by simp, by rwa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]⟩, rfl⟩

/-- **A pocket with a small base and a small arc is small.** -/
theorem pocket_ball {p : Pocket} (hp : p.ofChord c) (hb : p.base ⊆ pt '' hdat x r) (ha : c.run '' Icc p.first p.last ⊆ pt '' hdat x r) :
    closure (onSphere p.dom) ⊆ pt '' hdat x r := by
  have hhalf : onSphere p.dom ⊆ closure half := fun z hz => subset_closure (N6_6Region.dom_in hp hz).1
  have hcl : closure (onSphere p.dom) ⊆ closure half := closure_minimal hhalf isClosed_closure
  have hpole : ∀ v ∈ closure (onSphere p.dom), v ≠ pole := by
    intro v hv
    rcases N6_6Region.closed_cases hp hv with h | h | h
    · obtain ⟨z, -, rfl⟩ := h; exact OnePoint.coe_ne_infty z
    · exact hdat_ne (hb h)
    · exact hdat_ne (ha h)
  intro w hw
  -- the closed domain in the plane
  set K : Set ℂ := pt ⁻¹' closure (onSphere p.dom) with hK
  have hKc : IsCompact K := by
    have h1 : pt '' K = closure (onSphere p.dom) := by
      ext v; constructor
      · rintro ⟨z, hz, rfl⟩; exact hz
      · intro hv
        obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 (hpole v hv)
        exact ⟨z, by show pt z ∈ closure (onSphere p.dom); rw [show pt z = v from hz]; exact hv, hz⟩
    exact OnePoint.isOpenEmbedding_coe.isInducing.isCompact_iff.2 (by
      show IsCompact (pt '' K); rw [h1]; exact isClosed_closure.isCompact)
  obtain ⟨z, rfl⟩ : ∃ z, pt z = w := OnePoint.ne_infty_iff_exists.1 (hpole w hw)
  obtain ⟨v, hv, hmax⟩ := hKc.exists_isMaxOn ⟨z, hw⟩ (f := fun u : ℂ => dist u x) (by fun_prop)
  have hvr : dist v x ≤ r := by
    rcases N6_6Region.closed_cases hp hv with hd | hd | hd
    · exfalso
      obtain ⟨v', hv', e⟩ := hd
      have e' : v' = v := OnePoint.coe_injective e
      subst e'
      have hsub : points p.dom ⊆ closedBall (x:ℂ) (dist v' x) := fun u hu => mem_closedBall.2 (hmax (show u ∈ K from subset_closure (mem_image_of_mem pt hu)))
      have hi := interior_maximal hsub p.dom.2 hv'
      rw [interior_closedBall', mem_ball] at hi
      exact lt_irrefl _ hi
    · obtain ⟨u, hu, e⟩ := hb hd
      have e' : u = v := OnePoint.coe_injective e
      subst e'; rw [dist_eq_norm]; exact hu.2
    · obtain ⟨u, hu, e⟩ := ha hd
      have e' : u = v := OnePoint.coe_injective e
      subst e'; rw [dist_eq_norm]; exact hu.2
  refine ⟨z, ⟨?_, ?_⟩, rfl⟩
  · exact N1_1.mem_closure_half (hcl hw)
  · rw [← dist_eq_norm]; exact (hmax hw).trans hvr

/-- **The curve from a point between two visits runs along the chord.** -/
theorem Tie.catch (T : Tie c D x R) {p₀ p p' y₁ y₂ s₁ s₂ : ℝ} (hr : r < R) (hrx : r < |x|) (h0 : 0 ≤ p₀) (hpp : p ≤ p') (hp1 : p' < 1)
    (hin : c.run '' Icc p₀ p' ⊆ pt '' hdat x r) (hs₁ : s₁ ∈ Icc p₀ p) (e₁ : c.run s₁ = realPt y₁) (hy₁ : y₁ ≤ x)
    (hs₂ : s₂ ∈ Icc p₀ p) (e₂ : c.run s₂ = realPt y₂) (hy₂ : x ≤ y₂) :
    ∃ q₀ q, 0 ≤ q₀ ∧ q₀ ≤ q ∧ q < 1 ∧ D.run '' Icc 0 q ⊆ pt '' hdat x r ∧ Lk c.run D.run p q₀ p' q := by
  have hin' : ∀ {t}, t ∈ Icc p₀ p → c.run t ∈ pt '' hdat x r := fun ht => hin ⟨_, ⟨ht.1, ht.2.trans hpp⟩, rfl⟩
  have hI : ∀ {t}, t ∈ Icc p₀ p → t ∈ Icc (0:ℝ) 1 := fun ht => ⟨h0.trans ht.1, ht.2.trans (hpp.trans hp1.le)⟩
  have d₁ := hdat_real (e₁ ▸ hin' hs₁)
  have d₂ := hdat_real (e₂ ▸ hin' hs₂)
  have n₁ : y₁ < x := lt_of_le_of_ne hy₁ fun e => T.off (by rw [← e, ← e₁]; exact ⟨s₁, hI hs₁, rfl⟩)
  have n₂ : x < y₂ := lt_of_le_of_ne hy₂ fun e => T.off (by rw [e, ← e₂]; exact ⟨s₂, hI hs₂, rfl⟩)
  -- the pocket
  obtain ⟨P, hP, hf, hl, hxP, hbase⟩ : ∃ P : Pocket, P.ofChord c ∧ p₀ ≤ P.first ∧ P.last ≤ p ∧ realPt x ∈ P.base ∧ P.base ⊆ pt '' hdat x r := by
    have key : ∀ (σ : Side) (a b s t : ℝ), 0 < σ.sign * x → 0 < σ.sign * a → 0 < σ.sign * b → |a| < |x| → |x| < |b| → s ∈ Icc p₀ p → t ∈ Icc p₀ p →
        c.run s = realPt a → c.run t = realPt b → |a - x| ≤ r → |b - x| ≤ r →
        ∃ P : Pocket, P.ofChord c ∧ p₀ ≤ P.first ∧ P.last ≤ p ∧ realPt x ∈ P.base ∧ P.base ⊆ pt '' hdat x r := by
      intro σ a b s t hx ha hb hax hxb hs ht ea eb da db
      have cs : s ∈ contacts σ c := ⟨hI hs, by show c.run s ∈ N5_3Fin.shore σ; rw [ea]; exact subset_closure ⟨a, ha, rfl⟩⟩
      have ct : t ∈ contacts σ c := ⟨hI ht, by show c.run t ∈ N5_3Fin.shore σ; rw [eb]; exact subset_closure ⟨b, hb, rfl⟩⟩
      obtain ⟨P, hP, hPs, h1, h2, h3⟩ := pocket_between T.good cs ct hx T.off (by rw [ea]; exact height_abs hax) (by rw [eb]; exact height_abs hxb)
      refine ⟨P, hP, hs.1.trans h1, h2.trans ht.2, h3, fun q hq => ?_⟩
      obtain ⟨y, hy, rfl⟩ := hP.2.2.2.2.2.1 hq
      rw [hPs] at hy
      have hy' : 0 < σ.sign * y := hy
      have hyh : heightOf (realPt y) ∈ Ioo (heightOf (c.run P.first)) (heightOf (c.run P.last)) := by
        rw [← height_base T.good hP hPs]; exact mem_image_of_mem _ hq
      obtain ⟨cf, cl⟩ := left_contacts hP hPs
      have hm := contact_order (σ := σ) T.good
      have k1 : heightOf (realPt a) < heightOf (realPt y) := by
        rw [← ea]; exact (hm.monotoneOn cs cf h1).trans_lt hyh.1
      have k2 : heightOf (realPt y) < heightOf (realPt b) := by
        rw [← eb]; exact hyh.2.trans_le (hm.monotoneOn cl ct h2)
      have k1' : |a| < |y| := by
        by_contra hn
        rcases (not_lt.1 hn).lt_or_eq with h | h
        · exact absurd (height_abs h) (not_lt.2 k1.le)
        · rw [N5_3Fin.abs_inj hy'.le ha.le h] at k1; exact lt_irrefl _ k1
      have k2' : |y| < |b| := by
        by_contra hn
        rcases (not_lt.1 hn).lt_or_eq with h | h
        · exact absurd (height_abs h) (not_lt.2 k2.le)
        · rw [N5_3Fin.abs_inj hy'.le hb.le h.symm] at k2; exact lt_irrefl _ k2
      apply real_hdat
      cases σ
      · simp only [Side.sign] at hx ha hb hy'
        rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at k1' k2'
        rw [abs_le] at da db ⊢
        constructor <;> linarith [da.1, da.2, db.1, db.2]
      · simp only [Side.sign] at hx ha hb hy'
        rw [abs_of_pos (by linarith), abs_of_pos (by linarith)] at k1' k2'
        rw [abs_le] at da db ⊢
        constructor <;> linarith [da.1, da.2, db.1, db.2]
    rw [abs_le] at d₁ d₂
    rcases lt_or_gt_of_ne (show x ≠ 0 from fun e => by rw [e, abs_zero] at hrx; linarith) with hx | hx
    · rw [abs_of_neg hx] at hrx
      refine key .left y₂ y₁ s₂ s₁ (by simp only [Side.sign]; linarith) (by simp only [Side.sign]; linarith) (by simp only [Side.sign]; linarith)
        ?_ ?_ hs₂ hs₁ e₂ e₁ (abs_le.2 d₂) (abs_le.2 d₁)
      · rw [abs_of_neg (by linarith), abs_of_neg hx]; linarith
      · rw [abs_of_neg hx, abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos hx] at hrx
      refine key .right y₁ y₂ s₁ s₂ (by simp only [Side.sign]; linarith) (by simp only [Side.sign]; linarith) (by simp only [Side.sign]; linarith)
        ?_ ?_ hs₁ hs₂ e₁ e₂ (abs_le.2 d₁) (abs_le.2 d₂)
      · rw [abs_of_pos (by linarith), abs_of_pos hx]; linarith
      · rw [abs_of_pos hx, abs_of_pos (by linarith)]; linarith
  have harc : c.run '' Icc P.first P.last ⊆ pt '' hdat x r := by
    rintro _ ⟨t, ht, rfl⟩; exact hin' ⟨hf.trans ht.1, ht.2.trans hl⟩
  have hball := pocket_ball hP hbase harc
  -- the first meeting
  obtain ⟨t, ht, h6, u, hu, h7⟩ := meets_in hP T.start T.upper hxP (T.meets P hP (hl.trans_lt (hpp.trans_lt hp1)) hxP fun y hy =>
    (hdat_real (hbase hy)).trans_lt hr)
  have hu1 : u ∈ Icc p₀ p := ⟨hf.trans hu.1, hu.2.trans hl⟩
  have hu2 : u ∈ Ico (0:ℝ) 1 := ⟨(hI hu1).1, hu1.2.trans_lt (hpp.trans_lt hp1)⟩
  have hT := T.agrees u hu2 t ht h7
  -- the end of `D` is not in the half-ball
  have hend : D.run 1 ∉ pt '' hdat x r := by
    rintro ⟨z, hz, e⟩
    rcases T.far with h | h
    · rw [h] at e; exact OnePoint.coe_ne_infty z e
    · rw [← e] at h; exact absurd (h.trans hz.2) (not_le.2 hr)
  obtain ⟨q, hq, k⟩ := hT.upto T.good.1 T.simple hu2.1 ht.1 (e := p') ⟨hu1.2.trans hpp, hp1.le⟩ fun y hy e =>
    hend (e ▸ hin ⟨y, ⟨hu1.1.trans hy.1, hy.2.le⟩, rfl⟩)
  have hq1 : q < 1 := lt_of_le_of_ne hq.2 fun e => hend (by
    rw [← e, ← k.top]; exact hin ⟨p', ⟨hu1.1.trans (hu1.2.trans hpp), le_rfl⟩, rfl⟩)
  have iA : InjOn c.run (Icc 0 1) := T.good.1
  have iB : InjOn D.run (Icc 0 1) := T.simple
  obtain ⟨q₀, hq₀, -, k2⟩ := k.cut (run_c c).continuousOn (iA.mono (Icc_subset_Icc hu2.1 hp1.le)) (run_c D).continuousOn
    (iB.mono (Icc_subset_Icc ht.1 hq1.le)) (s := p) ⟨hu1.2, hpp⟩
  refine ⟨q₀, q, ht.1.trans hq₀.1, hq₀.2, hq1, ?_, k2⟩
  rw [← Icc_union_Icc_eq_Icc ht.1 hq.1, image_union, ← k.image]
  exact union_subset (h6.trans hball) ((image_mono (Icc_subset_Icc hu1.1 le_rfl)).trans hin)

end IGBlueprint.Lib.N65_1Fin.ArmS
