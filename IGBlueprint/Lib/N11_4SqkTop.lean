import IGBlueprint.Lib.N11_4SqkQua
import IGBlueprint.Lib.N11_4SqkGat
import IGBlueprint.Lib.N11_4TfhTop
import IGBlueprint.Lib.N24_5I

/-! # Node 11.4, the middle of a walk: `RoomStep`

`roomStep`: in the good coordinates of `change` the discs of `N11_4Rga.uniform` with rational centres and scales. The energy of a test function which tells `S`
from `T` gives the relative distance of `[q₁, q₂]` from the outer part of the line. `N11_4Awg.thin` gives the derivative: by `three` a small disc about the value
at the centre misses `S` or one of the two arcs, and each of them lies over a long interval of the line beside or below the centre. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric

namespace IGBlueprint.Lib.N11_4Sqk

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sqg IGBlueprint.Lib.N11_4Scw
open IGBlueprint.Lib.N14_1FinTrcFwd (Tfn)
open IGBlueprint.Lib.N10_7Fin (Zp)
open IGBlueprint.Lib.N11_4FrG (radius_params)
open IGBlueprint.Lib.N11_4Avg (Dsc rgate inr aff)
open IGBlueprint.Lib.N11_4Rga (Dsk Serves lsph relC relC_pos relC_le uniform fin_lower fin_upper mem_ball_I)
open IGBlueprint.Lib.N11_4Awg (Tri Cmp Over thin scale)
open IGBlueprint.Lib.N11_4Tfh (seg seg_conn seg_half seg_pt norm_real_sub cmp_seg arch_of)
open IGBlueprint.Lib.N16_1Fin (Mob)

/-- **A small disc misses `S` or one of the two arcs.** -/
theorem three {S T : Set Sph} {σ : ℝ} (hS : IsClosed S) (hT : IsClosed T) (hST : Disjoint S T) (hσ : 0 < σ) (R : ℝ) :
    ∃ η > (0 : ℝ), ∀ w : ℂ, ‖w‖ ≤ R → ∀ X Y : Set Sph, (∀ p ∈ X, ∀ q ∈ Y, p ∉ T → q ∉ T → σ ≤ sdist p q) →
      Tri S S ∅ η w ∨ Tri X X ∅ η w ∨ Tri Y Y ∅ η w := by
  set G : Bool → Set ℂ := fun b => if b then {z | pt z ∉ S} else {z | pt z ∉ T} with hG
  have hGo : ∀ i, IsOpen (G i) := fun i => by
    cases i
    · exact hT.isOpen_compl.preimage OnePoint.continuous_coe
    · exact hS.isOpen_compl.preimage OnePoint.continuous_coe
  obtain ⟨η, hη, h⟩ := lebesgue_number_lemma_of_metric (isCompact_closedBall (0 : ℂ) R) hGo fun w _ => by
    by_cases h1 : pt w ∈ S
    · exact mem_iUnion.2 ⟨false, fun h2 => disjoint_left.1 hST h1 h2⟩
    · exact mem_iUnion.2 ⟨true, h1⟩
  refine ⟨min η (σ / 8), lt_min hη (by positivity), fun w hw X Y hXY => ?_⟩
  obtain ⟨i, hi⟩ := h w (mem_closedBall_zero_iff.2 hw)
  have hb : ∀ z : ℂ, ‖z - w‖ < min η (σ / 8) → z ∈ G i := fun z hz => hi (mem_ball_iff_norm.2 (hz.trans_le (min_le_left _ _)))
  cases i
  · by_cases h1 : ∃ z : ℂ, ‖z - w‖ < min η (σ / 8) ∧ pt z ∈ X
    · obtain ⟨z, hz, hzX⟩ := h1
      refine Or.inr (Or.inr (Or.inr (Or.inl fun v hv hvY => ?_)))
      have h2 := hXY _ hzX _ hvY (hb z hz) (hb v hv)
      have h3 := (N24_5.sdist_pt_le z v).trans (mul_le_mul_of_nonneg_right Real.pi_le_four (norm_nonneg _))
      have h4 : ‖z - v‖ ≤ ‖z - w‖ + ‖v - w‖ := by
        rw [show z - v = (z - w) - (v - w) by ring]; exact norm_sub_le _ _
      have h5 := hz.trans_le (min_le_right _ _)
      have h6 := hv.trans_le (min_le_right _ _)
      linarith
    · push Not at h1
      exact Or.inr (Or.inl (Or.inr (Or.inl h1)))
  · exact Or.inl (Or.inr (Or.inl hb))

/-- The ends of the inner interval are different. -/
theorem inner_lt {N C S T : Set Sph} {σ : ℝ} {a b : Curve} {g : SphereMap} {p₁ q₁ q₂ p₂ : ℝ} (hST : Disjoint S T) (hσ : 0 < σ) (hT : Tame N C S T σ a b)
    (hc : ContinuousOn g (closure half)) (Q : Quad N C a b g p₁ q₁ q₂ p₂) : q₁ < q₂ := by
  refine Q.le.lt_of_ne fun e => ?_
  have hS : g (realPt q₁) ∈ S := hT.inS (Q.inner q₁ ⟨le_rfl, Q.le⟩)
  have hcr : Continuous fun x : ℝ => g (realPt x) :=
    hc.comp_continuous (OnePoint.continuous_coe.comp Complex.continuous_ofReal) fun x => N7_3Fin.realPt_mem x
  have ha : g (realPt q₁) ∈ a.trace := by
    obtain ⟨s₀, s₁, hs, α, -, h2, h3⟩ := Q.left
    refine (isCompact_Icc.image (N17_2Window.continuous_run a)).isClosed.mem_of_tendsto ((hcr.tendsto q₁).mono_left (nhdsWithin_le_nhds (s := Iio q₁))) ?_
    filter_upwards [Ioo_mem_nhdsLT Q.lt₁] with x hx
    rw [h3 x hx]
    exact mem_image_of_mem _ ⟨hs.lo.trans (h2 hx).1.le, (h2 hx).2.le.trans hs.hi⟩
  have hb : g (realPt q₁) ∈ b.trace := by
    obtain ⟨s₀, s₁, hs, α, -, h2, h3⟩ := Q.right
    rw [e]
    refine (isCompact_Icc.image (N17_2Window.continuous_run b)).isClosed.mem_of_tendsto ((hcr.tendsto q₂).mono_left (nhdsWithin_le_nhds (s := Ioi q₂))) ?_
    filter_upwards [Ioo_mem_nhdsGT Q.lt₂] with x hx
    rw [h3 x hx]
    exact mem_image_of_mem _ ⟨hs.lo.trans (h2 hx).1.le, (h2 hx).2.le.trans hs.hi⟩
  have hn := disjoint_left.1 hST hS
  have := hT.sep _ ha _ hb hn hn
  rw [sdist_self] at this
  linarith

/-- **A disc of the family in a chart**: the numbers come before the chart. -/
theorem disc_good {N C S T : Set Sph} {σ R κ η m1 m2 M e δ : ℝ} {a b : Curve} {g : SphereMap} {O : Region} {p₁ q₁ q₂ p₂ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 4)
    (hthin : ∀ (Ψ : SphereMap), Zp Ψ → ∀ (A B O W : Set Sph) (β l : ℝ) (q : ℂ), 0 < l → m1 ≤ q.im → ‖q‖ ≤ M → Tri A B O η (localCoord Ψ (β + l * q)) →
      Over Ψ A β l κ → Over Ψ B β l κ → Cmp Ψ O β l W → e ≤ ‖deriv (localCoord Ψ) (β + l * q)‖ * l)
    (htri : ∀ w : ℂ, ‖w‖ ≤ Real.exp R → ∀ X Y : Set Sph, (∀ p ∈ X, ∀ q ∈ Y, p ∉ T → q ∉ T → σ ≤ sdist p q) →
      Tri S S ∅ η w ∨ Tri X X ∅ η w ∨ Tri Y Y ∅ η w)
    (F : Face N C a b) (hOc : O ⊆ (cutOf N C a b)ᶜ) (hLies : Lies N C R) (hTame : Tame N C S T σ a b) (hge : Extended g half O)
    (Q : Quad N C a b g p₁ q₁ q₂ p₂) (hp : 0 ≤ p₁) {L : ℂ → ℂ} {ρ α β l : ℝ} (hL : Dsk L) (hρ : 0 < ρ) (hρ1 : ρ < 1) (ha : 0 < α) (ha1 : α ≤ 1)
    (hout : ρ * Real.exp (4 * Real.pi * α) < 1) (hl : 0 < l) (hβ : β ∈ Ioo q₁ q₂) (hl0 : q₂ - q₁ < l) (hl1 : l < 2 * (q₂ - q₁))
    (hdist : ∀ v w : ℂ, pt v ∈ seg q₁ q₂ → pt w ∈ outS p₁ p₂ → κ * l ≤ ‖v - w‖) (hcm : m1 ≤ (L (ρ * I)).im) (hcM : ‖L (ρ * I)‖ ≤ M)
    (hm2 : 0 < m2) (hm2' : m2 ≤ ‖deriv L (ρ * I)‖ * (ρ * Real.pi)) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hδe : δ ≤ e * m2 / Real.exp R) (hδα : δ ≤ α)
    (hoff : Disjoint (outS p₁ p₂) (lsph (aff β l L) '' ball 0 1))
    (hold : ∀ y ∈ Icc q₁ q₂, ∃ w : ℂ, 0 ≤ w.im ∧ ‖w‖ < inr ρ α ∧ lsph (aff β l L) w = realPt y) :
    Good N C a b δ (g ∘ rgate (aff β l L) ρ α) := by
  have D : Dsc (aff β l L) := Dsc.of_dsk hL hl _
  have hqb : (ρ : ℂ) * I ∈ ball (0 : ℂ) 1 := mem_ball_I hρ hρ1
  set c : ℂ := L (ρ * I) with hc
  have hqi : 0 < c.im := (hL.up _ hqb).2 (by simpa using hρ)
  have hdL : 0 < ‖deriv L (ρ * I)‖ * (ρ * Real.pi) := hm2.trans_le hm2'
  have hz : Zp g := ch_zp (cut_half hOc) hge
  have hOh := cut_half hOc
  have hq : q₁ < q₂ := hβ.1.trans hβ.2
  have hβ0 := hβ.1
  have hβ1 := hβ.2
  -- the centre
  set b' : ℂ := (β : ℂ) + (l : ℂ) * c with hb
  have hbi : b'.im = l * (c).im := by rw [hb, add_im, ofReal_im, zero_add, im_ofReal_mul]
  have hb0 : 0 < b'.im := by rw [hbi]; exact mul_pos hl (hqi)
  have hbh : g (pt b') ∈ half := hOh (hge.1.2.2.1.mapsTo ⟨b', hb0, rfl⟩)
  have hpos : 0 < ‖localCoord g b'‖ := by
    obtain ⟨z, hz0, e⟩ := hbh
    show 0 < ‖value (g (pt b'))‖
    rw [← e]
    refine norm_pos_iff.2 fun h => ?_
    have h : z = 0 := h
    rw [h] at hz0; exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from hz0)
  have hup : ‖localCoord g b'‖ ≤ Real.exp R := by
    have h1 : g (pt b') ∉ N ∪ C := fun h => hOc (hge.1.2.2.1.mapsTo ⟨b', hb0, rfl⟩) (Or.inl (Or.inl (h.elim (fun h => Or.inl (Or.inr h)) Or.inr)))
    have h2 := (abs_le.1 (hLies _ (subset_closure hbh) h1)).2
    exact (Real.log_le_iff_le_exp hpos).1 h2
  -- the intervals beside and below the centre
  have hPl : κ * l ≤ q₁ - p₁ := by
    have h := hdist q₁ p₁ ⟨_, ⟨le_rfl, hq.le⟩, rfl⟩ (out_real (Or.inl le_rfl))
    rwa [norm_real_sub, abs_of_pos (sub_pos.2 Q.lt₁)] at h
  have hPr : κ * l ≤ p₂ - q₂ := by
    have h := hdist q₂ p₂ ⟨_, ⟨hq.le, le_rfl⟩, rfl⟩ (out_real (Or.inr le_rfl))
    rwa [norm_real_sub, abs_sub_comm, abs_of_pos (sub_pos.2 Q.lt₂)] at h
  have h1l : |(q₁ - β) / l| ≤ 1 := by rw [abs_div, abs_of_pos hl, div_le_one hl]; exact abs_le.2 ⟨by linarith, by linarith⟩
  have h2l : |(q₂ - β) / l| ≤ 1 := by rw [abs_div, abs_of_pos hl, div_le_one hl]; exact abs_le.2 ⟨by linarith, by linarith⟩
  have hOS : Over g S β l (κ) := by
    refine ⟨(q₁ - β) / l, 1, h1l, by simp, fun t ht => ?_⟩
    have e1 : (β : ℝ) + l * ((q₁ - β) / l + 1 * t) = q₁ + l * t := by field_simp; ring
    rw [e1]
    exact hTame.inS (Q.inner _ ⟨by nlinarith [ht.1], by nlinarith [ht.1, ht.2]⟩)
  have hOA : Over g a.trace β l (κ) := by
    refine ⟨(q₁ - β) / l, -1, h1l, by simp, fun t ht => ?_⟩
    have e1 : (β : ℝ) + l * ((q₁ - β) / l + -1 * t) = q₁ - l * t := by field_simp; ring
    rw [e1]
    obtain ⟨s₀, s₁, hs, α', -, h2, h3⟩ := Q.left
    have hx : q₁ - l * t ∈ Ioo p₁ q₁ := ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩
    rw [h3 _ hx]
    exact mem_image_of_mem _ ⟨hs.lo.trans (h2 hx).1.le, (h2 hx).2.le.trans hs.hi⟩
  have hOB : Over g b.trace β l (κ) := by
    refine ⟨(q₂ - β) / l, 1, h2l, by simp, fun t ht => ?_⟩
    have e1 : (β : ℝ) + l * ((q₂ - β) / l + 1 * t) = q₂ + l * t := by field_simp; ring
    rw [e1]
    obtain ⟨s₀, s₁, hs, α', -, h2, h3⟩ := Q.right
    have hx : q₂ + l * t ∈ Ioo q₂ p₂ := ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
    rw [h3 _ hx]
    exact mem_image_of_mem _ ⟨hs.lo.trans (h2 hx).1.le, (h2 hx).2.le.trans hs.hi⟩
  have hthin' : e ≤ ‖deriv (localCoord g) b'‖ * l := by
    have go : ∀ X : Set Sph, Tri X X ∅ η (localCoord g b') → Over g X β l (κ) → e ≤ ‖deriv (localCoord g) b'‖ * l := fun X h1 h2 =>
      hthin g hz _ _ _ _ β l (c) hl hcm hcM h1 h2 h2 (cmp_seg g hl)
    rcases htri _ hup a.trace b.trace hTame.sep with h | h | h
    · exact go _ h hOS
    · exact go _ h hOA
    · exact go _ h hOB
  refine good_gate F hOc hge Q hp D hρ ha ha1 hout hδ0 hδ1 hoff hold hδα ?_
  refine hδe.trans ?_
  have e1 : deriv (aff β l L) (ρ * I) = (l : ℝ) * deriv L (ρ * I) :=
    (((hL.diff.differentiableAt (isOpen_ball.mem_nhds hqb)).hasDerivAt.const_mul _).const_add _).deriv
  rw [e1, norm_mul, norm_real, Real.norm_of_nonneg hl.le]
  show _ ≤ ‖deriv (localCoord g) b'‖ * (l * ‖deriv L (ρ * I)‖ * (ρ * Real.pi)) / ‖localCoord g b'‖
  rw [show ‖deriv (localCoord g) b'‖ * (l * ‖deriv L (ρ * I)‖ * (ρ * Real.pi)) =
    ‖deriv (localCoord g) b'‖ * l * (‖deriv L (ρ * I)‖ * (ρ * Real.pi)) by ring]
  exact div_le_div₀ (mul_nonneg (by positivity) hdL.le) (mul_le_mul hthin' hm2' hm2.le (by positivity)) hpos hup

/-- **R3, room for a gate.** -/
theorem roomStep : RoomStep := by
  intro S T σ R hS hT hST hσ
  obtain ⟨u, E, c₀, c₁, hu, hcc, hu0, hu1⟩ := R11w.Rom.sep_fn hS hT hST
  have E0 : 0 ≤ E := hu.nonneg
  have hκ0 := relC_pos E
  have hκ1 := relC_le E0
  have hκ : 0 < relC E / 2 := by linarith
  obtain ⟨ι, hι, L₀, R₀, hL₀, hserve⟩ := uniform hκ
  -- one more disc, so that the family is not empty
  let L : Option ι → ℂ → ℂ := fun o => o.elim id L₀
  let R' : Option ι → ℝ := fun o => o.elim (1 / 2) R₀
  have hLR : ∀ o, Dsk (L o) ∧ 0 < R' o ∧ R' o < 1 := fun o => by
    cases o with
    | none => exact ⟨⟨differentiableOn_id, injOn_id _, rfl, fun _ _ => Iff.rfl, fun _ _ h => h⟩, by show (0 : ℝ) < 1 / 2; norm_num, by show (1 / 2 : ℝ) < 1; norm_num⟩
    | some i => exact ⟨(hL₀ i).1, (hL₀ i).2.1, (hL₀ i).2.2.1⟩
  choose ρ α hρ hρ1 ha ha1 hout hin hrρ using fun i => radius_params (hLR i).2.1 (hLR i).2.2
  set c : Option ι → ℂ := fun i => L i (ρ i * I) with hc
  have hqb : ∀ i, (ρ i : ℂ) * I ∈ ball (0 : ℂ) 1 := fun i => mem_ball_I (hρ i) (hρ1 i)
  have hqi : ∀ i, 0 < (c i).im := fun i => ((hLR i).1.up _ (hqb i)).2 (by simpa using hρ i)
  have hdL : ∀ i, 0 < ‖deriv (L i) (ρ i * I)‖ * (ρ i * Real.pi) := fun i => mul_pos (norm_pos_iff.2
    (QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball (hLR i).1.diff (hLR i).1.inj (hqb i))) (mul_pos (hρ i) Real.pi_pos)
  obtain ⟨m1, hm1, hm1'⟩ := fin_lower (fun i => (c i).im) hqi
  obtain ⟨m2, hm2, hm2'⟩ := fin_lower _ hdL
  obtain ⟨m3, hm3, hm3'⟩ := fin_lower α ha
  obtain ⟨M, hM1, hM⟩ := fin_upper fun i => ‖c i‖
  obtain ⟨η, hη, htri⟩ := three hS hT hST hσ (Real.exp R)
  obtain ⟨e, he, hthin⟩ := thin (κ := relC E / 2) (R := M) hη hκ (by linarith) hm1
  obtain ⟨en, hen⟩ := exists_surjective_nat ((Option ι × ℚ × {l : ℚ // 0 < l}) × ℚ × ℚ)
  have hlp : ∀ n, (0 : ℝ) < ((en n).1.2.2 : ℚ) := fun n => by exact_mod_cast (en n).1.2.2.2
  have hδ0 : 0 < min (min m3 (e * m2 / Real.exp R)) 1 := lt_min (lt_min hm3 (by positivity)) one_pos
  refine ⟨min (min m3 (e * m2 / Real.exp R)) 1,
    fun n => mb ((en n).2.1 : ℝ) 1 ((en n).2.2 : ℝ) ∘ rgate (aff ((en n).1.2.1 : ℝ) (((en n).1.2.2 : ℚ) : ℝ) (L (en n).1.1)) (ρ (en n).1.1) (α (en n).1.1),
    hδ0, fun n => ?_, fun N C a b _ hLies F hTame O hO hQ f hf => ?_⟩
  · have D := Dsc.of_dsk (hLR (en n).1.1).1 (hlp n) ((en n).1.2.1 : ℝ)
    have m : Mob (mb ((en n).2.1 : ℝ) 1 ((en n).2.2 : ℝ)) := mb_mob one_pos
    refine ⟨m.cont.comp_continuousOn (arch_of D (hρ _) (ha _) (hout _)).cont, fun z hz => m.closed ?_⟩
    obtain ⟨w, h, h1, h2⟩ := N11_4Tfh.gate_mem (L := aff ((en n).1.2.1 : ℝ) (((en n).1.2.2 : ℚ) : ℝ) (L (en n).1.1)) (hρ (en n).1.1) (ha _) (hout _) hz
    rw [h]; exact D.scl h2 h1
  -- the good coordinates
  obtain ⟨f₀, P₁, Q₁, Q₂, P₂, hf₀, Q₀⟩ := hQ
  have hOc : O ⊆ (cutOf N C a b)ᶜ := by
    obtain ⟨z, -, e⟩ := hO
    rw [e]; exact connectedComponentIn_subset _ _
  have hOh := cut_half hOc
  obtain ⟨r, s, y, A, B, hy, hA, hP, hE⟩ := change hOh hf hf₀ P₁ P₂
  set g : SphereMap := f ∘ mb r 1 s with hg
  have hge : Extended g half O := (mb_mob one_pos).pre hf
  have Q := quad_change hA hy hE Q₀
  set p₁ := nw y A B P₁
  set q₁ := nw y A B Q₁
  set q₂ := nw y A B Q₂
  set p₂ := nw y A B P₂
  have hp : 0 < p₁ := hP
  have hz : Zp g := ch_zp hOh hge
  have hq := inner_lt hST hσ hTame hge.2 Q
  obtain ⟨β, hβ0, hβ1⟩ := exists_rat_btwn hq
  obtain ⟨l, hl0, hl1⟩ := exists_rat_btwn (show q₂ - q₁ < 2 * (q₂ - q₁) by linarith)
  have hl : (0 : ℝ) < l := by linarith
  have hdist : ∀ v w : ℂ, pt v ∈ seg q₁ q₂ → pt w ∈ outS p₁ p₂ → relC E / 2 * l ≤ ‖v - w‖ := fun v w hv hw => by
    have h := N11_4Avg.rel_dist₂ hz hu hcc (seg_conn q₁ q₂) (seg_half _ _)
      (by rintro _ ⟨x, hx, rfl⟩; exact hu0 _ (hTame.inS (Q.inner x hx))) (T := outS p₁ p₂) out_conn out_half out_pole
      (by
        rintro _ (rfl | ⟨x, hx, rfl⟩)
        · exact hu1 _ (hTame.inT Q.far)
        · exact hu1 _ (hTame.inT (Q.outer x hx))) (β := (q₁ : ℂ)) (m := (q₂ : ℂ)) ⟨_, ⟨le_rfl, hq.le⟩, rfl⟩ ⟨_, ⟨hq.le, le_rfl⟩, rfl⟩
      (by rw [norm_real_sub]; exact abs_pos.2 (sub_ne_zero.2 hq.ne')) hv hw
    rw [norm_real_sub, abs_of_pos (sub_pos.2 hq)] at h
    exact le_trans (by nlinarith) h
  obtain ⟨T', W', hAp, hser⟩ := scale (T := outS p₁ p₂) out_conn out_pole
    (by rw [← N7_3Fin.realPt_zero]; exact out_real (Or.inl hp.le)) out_half
    (seg_conn q₁ q₂) (seg_half _ _) (by rintro ⟨y, -, h⟩; exact OnePoint.coe_ne_infty _ h) hl ⟨(β : ℝ), ⟨hβ0.le, hβ1.le⟩, rfl⟩
    (fun w hw => by
      obtain ⟨x, hx, rfl⟩ := seg_pt hw
      rw [norm_real_sub]; exact abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩) hdist
  obtain ⟨i₀, hi₀⟩ := hserve _ _ hAp
  obtain ⟨hoff, hhold⟩ := hser _ _ hi₀
  set i : Option ι := some i₀ with hi
  obtain ⟨n, hn⟩ := hen ((i, β, ⟨l, by exact_mod_cast hl⟩), r, s)
  refine ⟨n, ?_⟩
  show Good N C a b _ (f ∘ (mb ((en n).2.1 : ℝ) 1 ((en n).2.2 : ℝ) ∘ rgate (aff ((en n).1.2.1 : ℝ) (((en n).1.2.2 : ℚ) : ℝ) (L (en n).1.1)) (ρ (en n).1.1) (α (en n).1.1)))
  rw [hn]
  show Good N C a b _ (g ∘ rgate (aff (β : ℝ) (l : ℝ) (L i)) (ρ i) (α i))
  exact disc_good hκ (by linarith) hthin htri F hOc hLies hTame hge Q hp.le (hLR i).1 (hρ i) (hρ1 i) (ha i) (ha1 i) (hout i) hl ⟨hβ0, hβ1⟩ hl0 hl1 hdist
    (hm1' i) (hM i) hm2 (hm2' i) hδ0 (min_le_right _ _) ((min_le_left _ _).trans (min_le_right _ _))
    (((min_le_left _ _).trans (min_le_left _ _)).trans (hm3' i)) hoff fun x hx => by
      obtain ⟨w, hw, e⟩ := hhold (pt (x : ℂ)) ⟨x, hx, rfl⟩
      exact ⟨w, hw.1, hw.2.trans_lt (hin i), e⟩

end IGBlueprint.Lib.N11_4Sqk
