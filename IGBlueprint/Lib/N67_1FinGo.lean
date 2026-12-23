import IGBlueprint.Lib.N67_1FinFld
import IGBlueprint.Lib.N67_1FinImg
import IGBlueprint.Lib.N67_1FinOpn
import IGBlueprint.Lib.N33_1FinBase

/-!
# Node 67.1: two walks in exchanged planes from common restarts

The version of `N59_1Fin.common_go` for a walk `A` and a walk `B` in the exchanged plane. `MeetX`, `AheadX`: common pieces, up to the exchange. `cross_go`: two walks
which restart at a common time, and agree until a later time where `A` is at the real point `y`, go on together.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ComplexConjugate Real ComplexOrder

namespace IGBlueprint.Lib.N67_1Fin

open IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N27_4Fin (Plate)
open IGBlueprint.Lib.N62_8Fin (Sample Carrier Reads)
open IGBlueprint.Lib.N62_4 (DiskRadii diskRadiiNest diskCodeValid ChartCodeGood openingWord)
open IGBlueprint.Lib.N62_4ChartLaw (gauss primCode logCode)
open QuantumZipper (Hbar)
open IGBlueprint.Lib.N33_1Fin (exchange_pt)

/-- The pieces which end at the times `t` and `v` are the same up to the exchange. -/
def MeetX (A B : Curve) (t v : ℝ) : Prop := ∃ a ∈ Ico (0 : ℝ) t, ∃ b ∈ Ico (0 : ℝ) v, A.part a t = (B.part b v).map exchange

/-- The two curves are the same up to the exchange for some time after `t` and `v`. -/
def AheadX (A B : Curve) (t v : ℝ) : Prop := ∃ p ∈ Ioc t 1, ∃ q ∈ Ioc v 1, A.part t p = (B.part v q).map exchange

variable {A B : Curve} {a b t v a₀ b₀ u e : ℝ}

theorem ex_trace (X : Curve) : (X.map exchange).trace = exchange '' X.trace :=
  N4_1.trace_map_compact (N4_1.isCompact_trace X) subset_rfl ex_cont.continuousOn

theorem ex_image (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ 1) (hb : 0 ≤ b) (hbv : b ≤ v) (hv : v ≤ 1)
    (h : A.part a t = (B.part b v).map exchange) : A.run '' Icc a t = exchange '' (B.run '' Icc b v) := by
  rw [← N47_3Fin.trace_part A ha hat ht, ← N47_3Fin.trace_part B hb hbv hv, h, ex_trace]

theorem Xch.ahead {φ : ℝ → ℝ} (h : Xch B φ) (hB : B.Simple) (hv : v ∈ Ico (0 : ℝ) 1) (hA : Ahead A (B.map exchange) t (φ v)) : AheadX A B t v := by
  obtain ⟨p, hp, q, hq, h1⟩ := hA
  have hv' : v ∈ Icc (0 : ℝ) 1 := ⟨hv.1, hv.2.le⟩
  obtain ⟨q', hq', rfl⟩ := Param.surj h (t := q) ⟨(h.mem hv').1.trans hq.1.le, hq.2⟩
  have h2 : v < q' := (h.mono.lt_iff_lt hv' hq').1 hq.1
  exact ⟨p, hp, q', ⟨h2, hq'.2⟩, h1.trans (h.part hB hv.1 h2 hq'.2)⟩

/-- Points of the exchanged disc. -/
theorem ball_ex {y ρ : ℝ} (hρ : 0 < ρ) (hy : ρ < |y|) {ζ : ℂ} (h : ζ ≠ 0) :
    -ζ⁻¹ ∈ ball ((-y / (y ^ 2 - ρ ^ 2) : ℝ) : ℂ) (ρ / (y ^ 2 - ρ ^ 2)) ↔ ζ ∈ ball (y : ℂ) ρ := by
  have h1 := jp_ball (q := 0) (y := y) hρ (by rwa [zero_sub, abs_neg]) (ζ := ζ) (by rwa [Complex.ofReal_zero])
  rw [zero_sub, neg_sq] at h1
  rw [← h1]
  unfold jp
  rw [Complex.ofReal_zero, Complex.ofReal_one, sub_zero, zero_sub, one_div]

theorem ball_ne {y ρ : ℝ} (hy : ρ < |y|) {ζ : ℂ} (h : ζ ∈ ball (y : ℂ) ρ) : ζ ≠ 0 := fun h0 => by
  rw [h0, mem_ball, Complex.dist_eq, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs] at h; linarith

theorem ball_ex' {y ρ : ℝ} (hρ : 0 < ρ) (hy : ρ < |y|) {w : ℂ} (h : w ∈ ball ((-y / (y ^ 2 - ρ ^ 2) : ℝ) : ℂ) (ρ / (y ^ 2 - ρ ^ 2))) :
    -w⁻¹ ∈ ball (y : ℂ) ρ ∧ w = -(-w⁻¹)⁻¹ := by
  have hE : 0 < y ^ 2 - ρ ^ 2 := by have := sq_lt_sq.2 (show |ρ| < |y| by rwa [abs_of_pos hρ]); linarith
  have hw : w ≠ 0 := ball_ne (by rw [abs_div, abs_neg, abs_of_pos hE]; exact (div_lt_div_iff_of_pos_right hE).2 hy) h
  have h1 : w = -(-w⁻¹)⁻¹ := by rw [inv_neg, neg_neg, inv_inv]
  refine ⟨(ball_ex hρ hy (neg_ne_zero.2 (inv_ne_zero hw))).1 ?_, h1⟩
  rwa [← h1]

variable {k : ℝ} {C : Set Sample} {G : ∀ i : DiskRadii, Word × Fld (diskRadiiNest i).middle.inside → Curve}
  {Q : ∀ i : DiskRadii, (ℕ → ℝ) × Curve → Curve} {E : ∀ i : DiskRadii, (ℕ → ℝ) × HField → Fld (diskRadiiNest i).middle.inside}
  {bA bB : Steps} {gA gB : HField} {r r' x y ρ p q : ℝ} {S S' : Curve} {σ : Side}

/-- The comparison of `N62_4` for two charts which are related by `P`. The two physical curves are `A` and `D`. -/
theorem cross_end (hk : 0 < k) (hC : Loaded k C G Q E) {fA fB P : ℂ → ℂ} {U K : Set ℂ} {μ : ℂ → ℝ} (hUo : IsOpen U) (hP : Cross σ fA fB U P)
    (k1 : IsCompact K) (k2 : IsPreconnected K) (k3 : (0 : ℂ) ∈ K) (k4 : IsPreconnected Kᶜ) (k5 : MapsTo conj K K) (k7 : K ⊆ U)
    (hμ : Lift (U ∩ H) P μ) {w₁ w₂ : Word} {c₁ c₂ : Curve} {h₁ h₂ : HField} (hm₁ : ∀ m ∈ w₁.marks, (m : ℂ) ∈ K → m = 0)
    (hm₂ : ∀ m ∈ w₂.marks, (m : ℂ) ∈ P '' K → m = 0)
    (hG : ∀ V : Set ℂ, IsOpen V → (0 : ℂ) ∈ V → ∃ w : ℝ, (w : ℂ) ∈ V ∧ Tendsto μ (𝓝[H] (w : ℂ)) (𝓝 0)) (hsymU : ∀ z ∈ U, conj z ∈ U)
    (mA : (w₁, (c₁, h₁)) ∈ C) (mB : (w₂, (c₂, h₂)) ∈ C) (hf : restrictField (upWin hUo) h₁ = coordField (upWin hUo) P μ (chi k) h₂)
    (sA : c₁.start = pt 0) (sB : c₂.start = pt 0) (trA : c₁.trace ⊆ closure half) (trB : c₂.trace ⊆ closure half) {F₁ F₂ : SphereMap}
    (cA : ContinuousOn F₁ (closure half)) (cB : ContinuousOn F₂ (closure half)) (iA : InjOn F₁ c₁.trace) (iB : InjOn F₂ c₂.trace)
    (N₁ : ¬ c₁.trace.Subsingleton) (N₂ : ¬ c₂.trace.Subsingleton) (hph : ∀ z ∈ U ∩ Hbar, F₁ (pt z) = exchange (F₂ (pt (P z)))) {A D : Curve}
    {a₀ d₀ t v u e q p s₁ s₂ t₁ t₂ τ₁ τ₂ : ℝ} {φ ψ : ℝ → ℝ} (hA : A.Simple) (hD : D.Simple) (ha₀ : a₀ ∈ Ico (0 : ℝ) t) (hd₀ : d₀ ∈ Ico (0 : ℝ) v)
    (hrun : A.run t = D.run v) (hq : q ∈ Ioc t 1) (hp : p ∈ Ioc v 1) (hφ : Param A (A.part a₀ q).run φ a₀ q) (hψ : Param D (D.part d₀ p).run ψ d₀ p)
    (hs₁ : s₁ ∈ Icc (0 : ℝ) 1) (ht₁ : t₁ ∈ Icc (0 : ℝ) 1) (hs₂ : s₂ ∈ Icc (0 : ℝ) 1) (ht₂ : t₂ ∈ Icc (0 : ℝ) 1) (es₁ : φ s₁ = u) (et₁ : φ t₁ = t)
    (es₂ : ψ s₂ = e) (et₂ : ψ t₂ = v) (l₁ : 0 < s₁) (l₂ : s₁ ≤ t₁) (l₃ : t₁ < 1) (r₁ : 0 < s₂) (r₂ : s₂ ≤ t₂) (r₃ : t₂ < 1)
    (hpre : A.part a₀ u = D.part d₀ e) (pA : c₁.map F₁ = A.part u q) (pB : c₂.map (exchange ∘ F₂) = D.part e p) (hτ₁ : τ₁ ∈ Ico (0 : ℝ) 1)
    (hτ₂ : τ₂ ∈ Ico (0 : ℝ) 1) (hz₁ : A.run t = F₁ (c₁.run τ₁)) (hz₂ : (exchange ∘ F₂) (c₂.run τ₂) = D.run v)
    (hret₁ : (c₁.part 0 τ₁).trace ⊆ pt '' K) (hret₂ : (c₂.part 0 τ₂).trace ⊆ pt '' (P '' K)) : Ahead A D t v := by
  have h0U := k7 k3
  have hsub : U ∩ H ⊆ H := inter_subset_right
  have hW : openingWord w₁ = openingWord w₂ := opening_cross hk hUo h0U hP.diff hP.zero (Complex.pos_iff.1 hP.pos).1 hP.symm hsymU hP.up hP.inj hμ hG
    (hC.reads _ mA) (hC.reads _ mB) hf
  obtain ⟨v', w', g1, g2, g3, g4, g5⟩ := N62_4.stopped_buffered_extension (k := k) (K := K) (U := U) k1 k2 k3 k4 k5 hUo k7
    (P := P) hP.diff hP.inj hP.zero hP.pos hP.symm (fun z hz => hP.up z hz.1 hz.2) (μ := μ) hμ
    (hC.ready _ mA) (hC.ready _ mB) hm₁ hm₂
    (fun V hV h0V => by
      obtain ⟨w, hw, h1⟩ := hG V hV h0V
      exact ⟨w, hw, h1.mono_left (nhdsWithin_mono _ hsub)⟩)
    (h₁ := h₁) (h₂ := h₂) hf
    (c := A.part a₀ q) (d := D.part d₀ p) (arc_simple hA ha₀.1 (ha₀.2.trans hq.1) hq.2) (arc_simple hD hd₀.1 (hd₀.2.trans hp.1) hp.2)
    sA sB trA trB hW (hC.test _ mA) (hC.test _ mB) hC.code
    (F := F₁) (G' := exchange ∘ F₂) (K₁ := closure half) (K₂ := closure half) isClosed_closure.isCompact isClosed_closure.isCompact cA
    (ex_cont.comp_continuousOn cB) trA trB iA (ex_inj.comp_injOn iB) N₁ N₂
    (fun z hz => ⟨mem_shut hz.2, mem_shut (hP.bar z hz.1 hz.2), hph z hz⟩)
    (s₁ := s₁) (s₂ := s₂) (p := t₁) (q := t₂) ⟨l₁, l₂.trans_lt l₃⟩ ⟨r₁, r₂.trans_lt r₃⟩ ⟨l₂, l₃⟩ ⟨r₂, r₃⟩
    (by rw [hφ.part hA (arc_simple hA ha₀.1 (ha₀.2.trans hq.1) hq.2) ha₀.1 hq.2 le_rfl l₁ hs₁.2,
          hψ.part hD (arc_simple hD hd₀.1 (hd₀.2.trans hp.1) hp.2) hd₀.1 hp.2 le_rfl r₁ hs₂.2, hφ.zero, hψ.zero, es₁, es₂]; exact hpre)
    (by rw [hφ.part hA (arc_simple hA ha₀.1 (ha₀.2.trans hq.1) hq.2) ha₀.1 hq.2 l₁.le (l₂.trans_lt l₃) le_rfl, hφ.one, es₁]; exact pA)
    (by rw [hψ.part hD (arc_simple hD hd₀.1 (hd₀.2.trans hp.1) hp.2) hd₀.1 hp.2 r₁.le (r₂.trans_lt r₃) le_rfl, hψ.one, es₂]; exact pB)
    (t := τ₁) (u := τ₂) hτ₁ hτ₂
    (by rw [← hφ.run t₁ ht₁, et₁]; exact hz₁.symm)
    (by rw [← hψ.run t₂ ht₂, et₂]; exact hz₂) hret₁ hret₂
  have I1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hv' : v' ∈ Icc (0 : ℝ) 1 := ⟨ht₁.1.trans g1.le, g2⟩
  have hw' : w' ∈ Icc (0 : ℝ) 1 := ⟨ht₂.1.trans g3.le, g4⟩
  rw [hφ.part hA (arc_simple hA ha₀.1 (ha₀.2.trans hq.1) hq.2) ha₀.1 hq.2 le_rfl (ht₁.1.trans_lt g1) g2,
    hψ.part hD (arc_simple hD hd₀.1 (hd₀.2.trans hp.1) hp.2) hd₀.1 hp.2 le_rfl (ht₂.1.trans_lt g3) g4, hφ.zero, hψ.zero] at g5
  refine ahead_of hA hD ha₀ hd₀ hrun (p := φ v') (q := ψ w') ?_ ?_ ?_ ?_ g5
  · rw [← et₁]; exact hφ.mono ht₁ hv' g1
  · exact (hφ.one ▸ hφ.mono.monotoneOn hv' I1 g2).trans hq.2
  · rw [← et₂]; exact hψ.mono ht₂ hw' g3
  · exact (hψ.one ▸ hψ.mono.monotoneOn hw' I1 g4).trans hp.2

/-- **Two walks in exchanged planes which restart at a common time go on together.** -/
theorem cross_go (hk : 0 < k) (hC : Loaded k C G Q E) (hA : A.Simple) (hB : B.Simple) (ht : t ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1)
    (ha₀ : a₀ ∈ Ico (0 : ℝ) t) (hb₀ : b₀ ∈ Ico (0 : ℝ) v) (h : A.part a₀ t = (B.part b₀ v).map exchange) (hy : A.run t = realPt y)
    (hρ : 0 < ρ) (hyρ : ρ < |y|) (hg : Swp k y gA gB)
    (hfar : ∀ z ∈ ball (y : ℂ) ρ, (pt z ∉ S.trace ∧ pt z ∉ A.run '' Icc 0 a₀) ∧ exchange (pt z) ∉ S'.trace ∧ exchange (pt z) ∉ B.run '' Icc 0 b₀)
    (hside : ∀ w : ℝ, (w : ℂ) ∈ ball (y : ℂ) ρ → 0 < σ.sign * (w - r) ∧ 0 < σ.sign * (-w⁻¹ - r'))
    (hch : ∀ w : ℝ, (w : ℂ) ∈ ball (y : ℂ) ρ → w ∈ bA.changes ∨ -w⁻¹ ∈ bB.changes → w = y) (hu : u ∈ Ioc a₀ t) (he : e ∈ Ioc (0 : ℝ) v)
    (hue : A.part u t = (B.part e v).map exchange) (hin : ∀ s ∈ Icc u t, ∃ z ∈ ball (y : ℂ) ρ, A.run s = pt z)
    (hcase : (u = t ∧ e = v) ∨ (y ∉ bA.changes ∧ -y⁻¹ ∉ bB.changes)) (hq : q ∈ Ioc t 1) (hp : p ∈ Ioc v 1) (RA : Restart C k bA gA r S A σ u x q)
    (RB : Restart C k bB gB r' S' B σ e (-x⁻¹) p) : AheadX A B t v := by
  have hy0 : y ≠ 0 := fun h => by rw [h, abs_zero] at hyρ; linarith
  -- the image of the second curve
  obtain ⟨κ, hκ⟩ := exists_xch hB
  have hB' := ex_simple hB
  have hv1 : v ∈ Icc (0 : ℝ) 1 := ⟨hv.1.le, hv.2.le⟩
  have hb1 : b₀ ∈ Icc (0 : ℝ) 1 := ⟨hb₀.1, hb₀.2.le.trans hv.2.le⟩
  have he1 : e ∈ Icc (0 : ℝ) 1 := ⟨he.1.le, he.2.trans hv.2.le⟩
  have hp1 : p ∈ Icc (0 : ℝ) 1 := ⟨hv.1.le.trans hp.1.le, hp.2⟩
  have hv' := hκ.memo hv
  have hb₀' : κ b₀ ∈ Ico 0 (κ v) := ⟨(hκ.mem hb1).1, hκ.mono hb1 hv1 hb₀.2⟩
  have hp' : κ p ∈ Ioc (κ v) 1 := ⟨hκ.mono hv1 hp1 hp.1, (hκ.mem hp1).2⟩
  have h' : A.part a₀ t = (B.map exchange).part (κ b₀) (κ v) := h.trans (hκ.part hB hb₀.1 hb₀.2 hv.2.le).symm
  have hrun : A.run t = exchange (B.run v) := by rw [← hκ.run v hv1]; exact (arc_run h').2
  have hu0 : 0 ≤ u := ha₀.1.trans hu.1.le
  have himg := ex_image hu0 hu.2 ht.2.le he.1.le he.2 hv.2.le hue
  have hut : A.run u = exchange (B.run e) := by
    rcases he.2.eq_or_lt with h1 | h1
    · have h2 : (B.part e v).run 0 = B.run e := N47_3Fin.run_part_zero ..
      have h3 := congrArg Curve.trace hue
      have h4 : A.run u ∈ A.run '' Icc u t := mem_image_of_mem _ ⟨le_rfl, hu.2⟩
      rw [himg, h1, Icc_self, image_singleton, image_singleton, mem_singleton_iff] at h4
      rw [h1]; exact h4
    · have h2 : A.part u t = (B.map exchange).part (κ e) (κ v) := hue.trans (hκ.part hB he.1.le h1 hv.2.le).symm
      rw [← hκ.run e he1]; exact (arc_run h2).1
  have hue' : A.part u t = (B.map exchange).part (κ e) (κ v) := by
    rcases he.2.eq_or_lt with h1 | h1
    · have h4 : A.run t ∈ A.run '' Icc u t := mem_image_of_mem _ ⟨hu.2, le_rfl⟩
      rw [himg, h1, Icc_self, image_singleton, image_singleton, mem_singleton_iff] at h4
      have h5 : u = t := hA ⟨hu0, hu.2.trans ht.2.le⟩ ⟨ht.1.le, ht.2.le⟩ (by rw [hut, h4, h1])
      rw [h5, h1]
      exact arc_point (by rw [hκ.run v hv1]; exact hrun)
    · exact hue.trans (hκ.part hB he.1.le h1 hv.2.le).symm
  have he0' : 0 < κ e := by have := hκ.mono ⟨le_rfl, zero_le_one⟩ he1 he.1; rwa [hκ.zero] at this
  obtain ⟨hbe', hpre⟩ := same_before hA hB' ha₀ ht.2.le hb₀' hv'.2.le h' hu ⟨he0', hκ.mono.monotoneOn he1 hv1 he.2⟩ hue'
  have hbe : b₀ < e := (hκ.mono.lt_iff_lt hb1 he1).1 hbe'
  have hpre' : A.part a₀ u = (B.part b₀ e).map exchange := hpre.trans (hκ.part hB hb₀.1 hbe he1.2)
  set y' : ℝ := -y / (y ^ 2 - ρ ^ 2) with hy'
  set ρ' : ℝ := ρ / (y ^ 2 - ρ ^ 2) with hρ'
  have hin' : ∀ s ∈ Icc e v, ∃ z ∈ ball (y' : ℂ) ρ', B.run s = pt z := fun s hs => by
    obtain ⟨s', hs', h1⟩ : exchange (B.run s) ∈ A.run '' Icc u t := himg ▸ mem_image_of_mem _ (mem_image_of_mem _ hs)
    obtain ⟨z, hz, h2⟩ := hin s' hs'
    have h3 := ball_ne hyρ hz
    refine ⟨-z⁻¹, (ball_ex hρ hyρ h3).2 hz, ?_⟩
    rw [← exchange_pt h3, ← h2, h1, N3_2.exchange_exchange]
  obtain ⟨fA, θA, w₁, c₁, h₁, F₁, tA, mA, eA, sA, trA, FA, cA, iA, pA, kA⟩ := RA
  obtain ⟨fB, θB, w₂, c₂, h₂, F₂, tB, mB, eB, sB, trB, FB, cB, iB, pB, kB⟩ := RB
  obtain ⟨φ₁, τ₁, S₁, N₁, P₁, hτ₁, hφ₁, hx₁, L₁⟩ := leg hA hu0 hu.2 hq.1 hq.2 hin tA sA trA FA cA iA pA
  obtain ⟨φ₂, τ₂, S₂, N₂, P₂, hτ₂, hφ₂, hx₂, L₂⟩ := leg hB he.1.le he.2 hp.1 hp.2 hin' tB sB trB FB cB iB pB
  have hx : (x : ℂ) ∈ ball (y : ℂ) ρ := by
    obtain ⟨z, hz, h1⟩ := hin u ⟨le_rfl, hu.2⟩
    rwa [show (x : ℂ) = z from OnePoint.coe_injective (hx₁.symm.trans h1)]
  -- the closed sets agree close to `y`
  have hT : ∀ z ∈ ball (y : ℂ) ρ, z ∈ seen S A u ↔ -z⁻¹ ∈ seen S' B e := by
    intro z hz
    obtain ⟨⟨n1, n2⟩, n3, n4⟩ := hfar z hz
    have hz0 := ball_ne hyρ hz
    rw [seen_iff hu0 (hu.2.trans ht.2.le), seen_iff he.1.le (he.2.trans hv.2.le), ← exchange_pt hz0]
    have h1 := ex_image ha₀.1 hu.1.le (hu.2.trans ht.2.le) hb₀.1 hbe.le (he.2.trans hv.2.le) hpre'
    have h0 : pt z ∈ exchange '' (B.run '' Icc b₀ e) ↔ exchange (pt z) ∈ B.run '' Icc b₀ e :=
      ⟨by rintro ⟨w, hw, h2⟩; rwa [← h2, N3_2.exchange_exchange], fun h2 => ⟨_, h2, N3_2.exchange_exchange _⟩⟩
    rw [← Icc_union_Icc_eq_Icc ha₀.1 hu.1.le, ← Icc_union_Icc_eq_Icc hb₀.1 hbe.le, image_union, image_union, h1, mem_union, mem_union, h0]
    constructor
    · rintro (h2 | h2 | h2)
      · exact absurd h2 n1
      · exact absurd h2 n2
      · exact Or.inr (Or.inr h2)
    · rintro (h2 | h2 | h2)
      · exact absurd h2 n3
      · exact absurd h2 n4
      · exact Or.inr (Or.inr h2)
  obtain ⟨K, k1, k2, k3, k4, k5, k6, k7, k8⟩ := leg_fill hA hu0 hq.2 tA sA P₁ hτ₁ L₁ (fun z hz => (hfar z hz).1.1)
    fun w hw => (hside w hw).1
  obtain ⟨P, hP⟩ := exists_cross tA tB hρ hyρ hx hT fun w hw => (hside w hw).2
  have hUo : IsOpen (zone fA y ρ) := zone_open tA.plate
  have hUb : ∀ z ∈ zone fA y ρ, z ∈ Hbar → fA z ∈ ball (y : ℂ) ρ := fun z hz hz' => zone_up hz hz'
  set U := zone fA y ρ with hU
  have hP0 := hP.zero
  have h0U : (0 : ℂ) ∈ U := k7 k3
  have hPeq := hP.eq
  have hPH := hP.bar
  have hsymU : ∀ z ∈ U, conj z ∈ U := fun z hz => zone_symm hz
  -- the marks
  have mark : ∀ w ∈ σ.ray, (w : ℂ) ∈ U → (fA w).re ∉ bA.changes ∧ -((fA w).re)⁻¹ ∉ bB.changes := by
    intro w hw hwU
    have h1 := tA.im_ray hw
    have h2 := hUb _ hwU (real_mem w)
    have h3 := tA.free w hw
    rw [real_of h1] at h2 h3
    have h6 : ∀ v₀ : ℝ, (fA w).re = v₀ → (v₀ : ℂ) ∈ ball (y : ℂ) ρ → (v₀ : ℂ) ∉ seen S A u → v₀ ∉ bA.changes ∧ -v₀⁻¹ ∉ bB.changes := by
      intro v₀ _ g2 g3
      rcases hcase with ⟨h4, -⟩ | h4
      · have h5 : (x : ℂ) = y := OnePoint.coe_injective (hx₁.symm.trans ((congrArg A.run h4).trans hy))
        have g4 : v₀ ≠ y := fun g5 => g3 (by rw [g5, ← h5]; exact tA.mem)
        exact ⟨fun g5 => g4 (hch _ g2 (Or.inl g5)), fun g5 => g4 (hch _ g2 (Or.inr g5))⟩
      · refine ⟨fun g5 => ?_, fun g5 => ?_⟩
        · have g6 := hch _ g2 (Or.inl g5); rw [g6] at g5; exact h4.1 g5
        · have g6 := hch _ g2 (Or.inr g5); rw [g6] at g5; exact h4.2 g5
    exact h6 _ rfl h2 h3
  have hm₁ : ∀ m ∈ w₁.marks, (m : ℂ) ∈ K → m = 0 := by
    intro m hm hmK
    refine (k8 m hmK).resolve_right fun h1 => ?_
    have h2 : m ≠ 0 := fun h3 => by rw [h3] at h1; exact absurd (show (0 : ℝ) < σ.sign * 0 from h1) (by simp)
    exact (mark m h1 (k7 hmK)).1 (kA m hm h2 (tA.free m h1))
  have hm₂ : ∀ m ∈ w₂.marks, (m : ℂ) ∈ P '' K → m = 0 := by
    rintro m hm ⟨z, hz, h1⟩
    have h2 : z.im = 0 := hP.im z (k7 hz) (by rw [h1, Complex.ofReal_im])
    have h3 := real_of h2
    rw [h3] at hz h1
    rcases k8 _ hz with h4 | h4
    · rw [h4, Complex.ofReal_zero, hP0] at h1
      exact Complex.ofReal_injective (h1.symm.trans Complex.ofReal_zero.symm)
    · exfalso
      have h5 : m ∈ σ.ray := by have := (hP.ray _ h4 (k7 hz)).2; rwa [h1, Complex.ofReal_re] at this
      have h6 : m ≠ 0 := fun h7 => by rw [h7] at h5; exact absurd (show (0 : ℝ) < σ.sign * 0 from h5) (by simp)
      have h7 := kB m hm h6 (tB.free m h5)
      rw [← h1, (hPeq _ (k7 hz) (real_mem _)).2, real_of (tA.im_ray h4), ← Complex.ofReal_inv, ← Complex.ofReal_neg, Complex.ofReal_re] at h7
      exact (mark _ h4 (k7 hz)).2 h7
  have hG : ∀ V : Set ℂ, IsOpen V → (0 : ℂ) ∈ V → ∃ w : ℝ, (w : ℂ) ∈ V ∧ Tendsto (turnOf y fA P θA θB) (𝓝[H] (w : ℂ)) (𝓝 0) := by
    intro V hV h0V
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 (hV.inter hUo) 0 ⟨h0V, h0U⟩
    have hs0 : 0 < δ / 2 := by positivity
    obtain ⟨hwV, hwU⟩ := hb (show ((σ.sign * (δ / 2) : ℝ) : ℂ) ∈ ball 0 δ by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_mul, show |σ.sign| = 1 by cases σ <;> simp [Side.sign],
        one_mul, abs_of_pos hs0]; linarith)
    exact ⟨_, hwV, cross_flat tA tB hyρ hUo hP hUb (ray_of σ hs0) hwU⟩
  -- the comparison
  have hpt : ∀ s ∈ Icc 0 τ₂, ∀ z, c₂.run s = pt z → z ∈ P '' K := by
    intro s hs z hz
    obtain ⟨g1, z', hz', g2, g3, g4⟩ := L₂ s hs
    have g5 : z' = z := OnePoint.coe_injective (g2.symm.trans hz)
    rw [g5] at hz' g3 g4
    obtain ⟨s', hs', g6⟩ : exchange (B.run (φ₂ s)) ∈ A.run '' Icc u t := himg ▸ mem_image_of_mem _ (mem_image_of_mem _ g1)
    have g7 := P₁.maps (le_refl 0) hτ₁.1 hτ₁.2.le
    rw [P₁.zero, hφ₁] at g7
    obtain ⟨s₁, hs₁, g8⟩ : s' ∈ φ₁ '' Icc 0 τ₁ := g7 ▸ hs'
    obtain ⟨-, z₁, hz₁, n1, n2, n3⟩ := L₁ s₁ hs₁
    have hz₁K : z₁ ∈ K := k6 s₁ hs₁ z₁ n1
    obtain ⟨n0, n5⟩ := hPeq z₁ (k7 hz₁K) hz₁
    have n4 : fB z = -(fA z₁)⁻¹ := OnePoint.coe_injective (by
      show pt (fB z) = pt (-(fA z₁)⁻¹)
      rw [← exchange_pt n0, n3, g8, g6, g4, N3_2.exchange_exchange])
    refine ⟨z₁, hz₁K, ?_⟩
    by_cases n6 : fB z ∈ seen S' B e
    · -- the tip
      have m1 : φ₂ s ≤ 1 := g1.2.trans hv.2.le
      obtain ⟨m9, m10⟩ := ball_ex' hρ hyρ g3
      have m11 : pt (fB z) ∉ S'.trace := by
        rw [m10, ← exchange_pt (ball_ne hyρ m9)]; exact (hfar _ m9).2.1
      have m2 : φ₂ s = e := not_seen hB he.1.le g1.1 m1 g4 m11 n6
      have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hτ₂.2.le⟩
      have m3 : s = 0 := P₂.mono.injOn hs01 ⟨le_rfl, zero_le_one⟩ (m2.trans P₂.zero.symm)
      have m4 : z = 0 := by
        rw [m3] at hz
        exact (OnePoint.coe_injective ((show pt 0 = c₂.run 0 from sB.symm).trans hz)).symm
      have m5 : A.run s' = A.run u := by rw [g6, m2]; exact hut.symm
      have m6 : s' = u := hA ⟨hu0.trans hs'.1, hs'.2.trans ht.2.le⟩ ⟨hu0, hu.2.trans ht.2.le⟩ m5
      have m7 : s₁ = 0 := P₁.mono.injOn ⟨hs₁.1, hs₁.2.trans hτ₁.2.le⟩ ⟨le_rfl, zero_le_one⟩ ((g8.trans m6).trans P₁.zero.symm)
      have m8 : z₁ = 0 := by
        rw [m7] at n1
        exact (OnePoint.coe_injective ((show pt 0 = c₁.run 0 from sA.symm).trans n1)).symm
      rw [m8, m4, hP0]
    · exact (tB.single hz' (hPH _ (k7 hz₁K) hz₁) (n4.trans n5.symm) n6).symm
  obtain ⟨φ, hφ⟩ := part_param hA ha₀.1 (ha₀.2.trans hq.1) hq.2
  obtain ⟨ψ, hψ⟩ := part_param hB' hb₀'.1 (hb₀'.2.trans hp'.1) hp'.2
  have sc := arc_simple hA ha₀.1 (ha₀.2.trans hq.1) hq.2
  have sd := arc_simple hB' hb₀'.1 (hb₀'.2.trans hp'.1) hp'.2
  have hev' : κ e ≤ κ v := hκ.mono.monotoneOn he1 hv1 he.2
  obtain ⟨s₁, hs₁, es₁⟩ := hφ.surj ⟨hu.1.le, hu.2.trans hq.1.le⟩
  obtain ⟨t₁, ht₁, et₁⟩ := hφ.surj ⟨ha₀.2.le, hq.1.le⟩
  obtain ⟨s₂, hs₂, es₂⟩ := hψ.surj ⟨hbe'.le, hev'.trans hp'.1.le⟩
  obtain ⟨t₂, ht₂, et₂⟩ := hψ.surj ⟨hb₀'.2.le, hp'.1.le⟩
  have I0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have I1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have l₁ : 0 < s₁ := (hφ.mono.lt_iff_lt I0 hs₁).1 (by rw [hφ.zero, es₁]; exact hu.1)
  have l₂ : s₁ ≤ t₁ := (hφ.mono.le_iff_le hs₁ ht₁).1 (by rw [es₁, et₁]; exact hu.2)
  have l₃ : t₁ < 1 := (hφ.mono.lt_iff_lt ht₁ I1).1 (by rw [et₁, hφ.one]; exact hq.1)
  have r₁ : 0 < s₂ := (hψ.mono.lt_iff_lt I0 hs₂).1 (by rw [hψ.zero, es₂]; exact hbe')
  have r₂ : s₂ ≤ t₂ := (hψ.mono.le_iff_le hs₂ ht₂).1 (by rw [es₂, et₂]; exact hev')
  have r₃ : t₂ < 1 := (hψ.mono.lt_iff_lt ht₂ I1).1 (by rw [et₂, hψ.one]; exact hp'.1)
  have hret₁ : (c₁.part 0 τ₁).trace ⊆ pt '' K := by
    rw [N47_3Fin.trace_part c₁ le_rfl hτ₁.1 hτ₁.2.le]
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨-, z, -, h1, -⟩ := L₁ s hs
    exact ⟨z, k6 s hs z h1, h1.symm⟩
  have hret₂ : (c₂.part 0 τ₂).trace ⊆ pt '' (P '' K) := by
    rw [N47_3Fin.trace_part c₂ le_rfl hτ₂.1 hτ₂.2.le]
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨-, z, -, h1, -⟩ := L₂ s hs
    exact ⟨z, hpt s hs z h1, h1.symm⟩
  have hmp : c₂.map (exchange ∘ F₂) = (B.map exchange).part (κ e) (κ p) := by
    rw [hκ.part hB he.1.le (he.2.trans_lt hp.1) hp.2, ← pB]
    exact (N17_2Chart.map_map isClosed_closure.isCompact isCompact_univ trB cB (mapsTo_univ _ _) ex_cont.continuousOn).symm
  refine hκ.ahead hB ⟨hv.1.le, hv.2⟩ (cross_end hk hC hUo hP k1 k2 k3 k4 k5 k7 (cross_lift hy0 tA.plate tB.plate hUo hP) hm₁ hm₂ hG hsymU mA mB
    (by rw [eA, eB]; exact cross_field hy0 tA.plate tB.plate hUo hP hg) sA sB trA trB cA cB iA iB N₁ N₂ (fun z hz => ?_) hA hB' ha₀ hb₀'
    (by rw [hκ.run v hv1]; exact hrun) hq hp' hφ hψ hs₁ ht₁ hs₂ ht₂ es₁ et₁ es₂ et₂ l₁ l₂ l₃ r₁ r₂ r₃ hpre pA hmp hτ₁ hτ₂ ?_ ?_ hret₁ hret₂)
  · obtain ⟨n1, n2⟩ := hPeq z hz.1 hz.2
    show F₁ (pt z) = exchange (F₂ (pt (P z)))
    rw [FA z hz.2, FB _ (hPH z hz.1 hz.2), n2, exchange_pt (neg_ne_zero.2 (inv_ne_zero n1)), inv_neg, neg_neg, inv_inv]
  · rw [← hφ₁]; exact P₁.run τ₁ ⟨hτ₁.1, hτ₁.2.le⟩
  · show exchange (F₂ (c₂.run τ₂)) = _
    rw [show F₂ (c₂.run τ₂) = B.run (φ₂ τ₂) from (P₂.run τ₂ ⟨hτ₂.1, hτ₂.2.le⟩).symm, hφ₂, hκ.run v hv1]

end IGBlueprint.Lib.N67_1Fin
