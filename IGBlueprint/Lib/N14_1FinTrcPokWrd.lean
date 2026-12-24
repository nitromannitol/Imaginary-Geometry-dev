import IGBlueprint.Lib.N14_1FinTrcPokOne
import IGBlueprint.Lib.N14_1FinTrcLstMat
import IGBlueprint.Lib.N5_2Ready

/-!
# Pulling back a pocket and a word

`mono_of`: a monotone map of the line from a relation which is increasing on one ray. `pull`: a crosscut off the cuts of a chart is the image of a
crosscut. `mix`: the word with the left side of one word and the right side of another one.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N14_1FinTrcPok
open IGBlueprint IGBlueprint.Lib.N14_1FinTrc IGBlueprint.Lib.N14_1FinTrcFwd
open IGBlueprint.Lib.N9_3Fin (Cht ext)

attribute [-instance] curveTopology

local notation "I" => unitInterval

/-- **A monotone map from a relation on one ray.** -/
theorem mono_of (j : Side) (P : ℝ → ℝ → Prop) (ex : ∀ t ∈ j.ray, ∃ r ∈ j.ray, P t r)
    (mo : ∀ t ∈ j.ray, ∀ t' ∈ j.ray, ∀ r r', P t r → P t' r' → |t| ≤ |t'| → |r| ≤ |r'|) :
    ∃ g : ℝ → ℝ, Monotone g ∧ g 0 = 0 ∧ ∀ t ∈ j.ray, g t ∈ j.ray ∧ P t (g t) := by
  classical
  choose! f hf hP using ex
  have key : ∀ t ∈ j.ray, ∀ t' ∈ j.ray, |t| ≤ |t'| → |f t| ≤ |f t'| := fun t ht t' ht' h => mo t ht t' ht' _ _ (hP t ht) (hP t' ht') h
  refine ⟨fun t => if t ∈ j.ray then f t else 0, fun s t hst => ?_, ite_eq_right fun h => ray_ne h rfl, fun t ht => ?_⟩
  · show (if s ∈ j.ray then f s else 0) ≤ if t ∈ j.ray then f t else 0
    by_cases hs : s ∈ j.ray <;> by_cases ht : t ∈ j.ray
    · rw [ite_eq_left hs, ite_eq_left ht]
      have a1 := hf s hs; have a2 := hf t ht
      have k1 := key s hs t ht; have k2 := key t ht s hs
      cases j <;> simp only [Side.ray, Side.sign, mem_ofPred_eq] at hs ht a1 a2
      · rw [abs_of_neg (by linarith), abs_of_neg (by linarith), abs_of_neg (by linarith), abs_of_neg (by linarith)] at k2
        linarith [k2 (by linarith)]
      · rw [abs_of_pos (by linarith), abs_of_pos (by linarith), abs_of_pos (by linarith), abs_of_pos (by linarith)] at k1
        exact k1 hst
    · rw [ite_eq_left hs, ite_eq_right ht]
      have a1 := hf s hs
      cases j <;> simp only [Side.ray, Side.sign, mem_ofPred_eq] at hs ht a1 <;> linarith
    · rw [ite_eq_right hs, ite_eq_left ht]
      have a1 := hf t ht
      cases j <;> simp only [Side.ray, Side.sign, mem_ofPred_eq] at hs ht a1 <;> linarith
    · rw [ite_eq_right hs, ite_eq_right ht]
  · show (if t ∈ j.ray then f t else 0) ∈ j.ray ∧ P t (if t ∈ j.ray then f t else 0)
    rw [ite_eq_left ht]; exact ⟨hf t ht, hP t ht⟩

/-- **The crosscut before the chart.** -/
theorem pull {φ : SphereMap} {C : Set Sph} {j : Side} {κ : ℝ → ℂ} {b c : ℝ} (h : Och φ C) (hs : Sct j κ b c) (hC : ∀ t ∈ I, pt (κ t) ∉ C)
    (hd : ∀ x ∈ j.ray, realPt x ∉ C) : ∃ (κ₀ : ℝ → ℂ) (b₀ c₀ : ℝ), Sct j κ₀ b₀ c₀ ∧ (∀ t ∈ I, φ (pt (κ₀ t)) = pt (κ t)) ∧ φ (realPt b₀) = realPt b ∧
      φ (realPt c₀) = realPt c := by
  obtain ⟨b₀, rb, eb⟩ := h.real_in hs.out fun x hx _ => hd x hx
  obtain ⟨c₀, rc, ec⟩ := h.real_in hs.inn fun x hx _ => hd x hx
  have i0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have cp : ContinuousOn (fun t => pt (κ t)) I := OnePoint.continuous_coe.comp_continuousOn hs.cont
  have hsub : (fun t => pt (κ t)) '' I ⊆ φ '' closure half := h.stay (isPreconnected_Icc.image _ cp)
    (by rintro _ ⟨t, ht, rfl⟩; exact closed_pt (hs.im_nonneg ht)) (by rintro _ ⟨t, ht, rfl⟩; exact hC t ht) ⟨0, i0, rfl⟩
    ⟨realPt b₀, real_closed _, by rw [eb]; show _ = pt (κ 0); rw [hs.zero]; rfl⟩
  set G : Sph → Sph := Function.invFunOn φ (closure half) with hG
  have hv : ∀ t ∈ I, G (pt (κ t)) ∈ closure half ∧ φ (G (pt (κ t))) = pt (κ t) := fun t ht =>
    ⟨Function.invFunOn_mem (hsub ⟨t, ht, rfl⟩), Function.invFunOn_eq (hsub ⟨t, ht, rfl⟩)⟩
  have hp : ∀ t ∈ I, pt (value (G (pt (κ t)))) = G (pt (κ t)) := fun t ht => N17_2Chart.pt_value fun e => by
    have := (hv t ht).2; rw [e, h.top] at this; exact OnePoint.coe_ne_infty _ this.symm
  have ends : ∀ t ∈ I, ∀ r r₀ : ℝ, κ t = r → φ (realPt r₀) = realPt r → value (G (pt (κ t))) = r₀ := fun t ht r r₀ e1 e2 => by
    have : G (pt (κ t)) = realPt r₀ := h.cht.inj (hv t ht).1 (real_closed _) (by rw [(hv t ht).2, e2, e1]; rfl)
    rw [this]; rfl
  refine ⟨fun t => value (G (pt (κ t))), b₀, c₀, ⟨?_, fun t ht t' ht' e => ?_, ends 0 i0 b b₀ hs.zero eb, ends 1 i1 c c₀ hs.one ec, fun t ht => ?_, rb, rc,
    lt_of_not_ge fun h1 => hs.lt.not_ge ((h.mono_iff rb rc eb ec).2 h1)⟩, fun t ht => ?_, eb, ec⟩
  · have h1 : ContinuousOn (fun t => pt (value (G (pt (κ t))))) I :=
      (((cont_invFunOn isClosed_closure.isCompact h.cht.cont h.cht.inj).mono hsub).comp cp fun t ht => ⟨t, ht, rfl⟩).congr hp
    exact OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff.2 h1
  · have e' : pt (value (G (pt (κ t)))) = pt (value (G (pt (κ t')))) := congrArg pt e
    rw [hp t ht, hp t' ht'] at e'
    have e2 := congrArg φ e'
    rw [(hv t ht).2, (hv t' ht').2] at e2
    exact hs.inj ht ht' (OnePoint.coe_injective e2)
  · have ht' := Ioo_subset_Icc_self ht
    refine N17_2Chart.mem_half.1 ?_
    rw [hp t ht']
    refine (h.hiff (hv t ht').1 (by rw [(hv t ht').2]; exact hC t ht')).1 ?_
    rw [(hv t ht').2]; exact ⟨_, hs.up t ht, rfl⟩
  · show φ (pt (value _)) = _
    rw [hp t ht, (hv t ht).2]

/-- The left side of `w` and the right side of `w'`. -/
def mix (w w' : Word) : Word := ⟨w.left, w'.right⟩

theorem mix_legal {w w' : Word} (h : w.legal) (h' : w'.legal) : (mix w w').legal := by
  refine ⟨⟨h.1.1, h.1.2.1, h'.1.2.2.1, h'.1.2.2.2⟩, fun s r hr => ?_⟩
  cases s
  · exact h.2 .left r hr
  · exact h'.2 .right r hr

theorem mix_bdd {w w' : Word} {f f₁ f₂ : SphereMap} {N : ℕ} {B : ℝ} (h : ChordData.bounded ⟨w, f₁⟩ N B) (h' : ChordData.bounded ⟨w', f₂⟩ N B) :
    ChordData.bounded ⟨mix w w', f⟩ N B := by
  intro s
  cases s
  · exact h .left
  · exact h' .right

/-- **Good data with a chart in front.** -/
theorem good_comp {d y : ChordData} {φ : SphereMap} (hd : d.good) (hφ : Cht φ) (hw : y.w.legal) (e : ∀ p ∈ closure half, y.f p = d.f (φ p)) : y.good := by
  have h1 := N14_1FinTrcLst.sem_comp (N14_1FinTrcLst.good_sem hd) hφ
  have h2 : IGBlueprint.Lib.N13_1Fin.Sem y.f :=
    ⟨h1.cont.congr e, h1.injh.congr fun p hp => (e p (subset_closure hp)).symm, fun p hp => by rw [e p (subset_closure hp)]; exact h1.up hp,
      h1.diff.congr fun z hz => congrArg value (e _ (closed_pt (le_of_lt hz)))⟩
  refine ⟨N5_2.ready_of_legal hw, N14_1FinTrcLst.sem_ext h2, ?_⟩
  rintro _ ⟨p, hp, rfl⟩; exact h2.up hp

end IGBlueprint.Lib.N14_1FinTrcPok
