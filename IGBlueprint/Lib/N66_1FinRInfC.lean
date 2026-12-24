import IGBlueprint.Lib.N66_1FinRInfB
import IGBlueprint.Lib.N65_4FinC3
import IGBlueprint.Lib.N65_4FinIOld
import IGBlueprint.Lib.N65_4FinISpl
import IGBlueprint.Lib.N53_1FinGenShf
import IGBlueprint.Lib.N62_8FinSt

/-!
# Node 66.1, `ReadStep`: the last excursion has no extra turns

`trk_inv`: the inverse of a clock. `walk_end`: the last stage of a walk which is in the half-plane near its end. `ae_inf`: near the end each bank has the
heights of its colour with no turns.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N66_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_4Fin (Plate FarTame)
open IGBlueprint.Lib.N47_2Fin (runOf)
open IGBlueprint.Lib.N59_1Fin (Wlk Stg ev)
open IGBlueprint.Lib.N62_8Fin (Sample Carrier Banked StageGood stand)
open IGBlueprint.Lib.N64_5Fin (Trk)
open IGBlueprint.Lib.N65_4Fin (AllIn)

/-- The inverse of a clock. -/
theorem trk_inv {F : SphereMap} {c X : Curve} {a b a' b' : ℝ} {χ : ℝ → ℝ} (h : Trk F c a b X a' b' χ) :
    ∃ ψ, ContinuousOn ψ (Icc a' b') ∧ StrictMonoOn ψ (Icc a' b') ∧ ψ a' = a ∧ ψ b' = b ∧ ∀ r ∈ Icc a' b', ψ r ∈ Icc a b ∧ χ (ψ r) = r := by
  have him : χ '' Icc a b = Icc a' b' := Subset.antisymm (by rintro _ ⟨t, ht, rfl⟩; exact h.maps ht) fun r hr => h.surj hr
  have h1 : ∀ r ∈ Icc a' b', Function.invFunOn χ (Icc a b) r ∈ Icc a b ∧ χ (Function.invFunOn χ (Icc a b) r) = r := fun r hr => by
    rw [← him] at hr; exact ⟨Function.invFunOn_mem hr, Function.invFunOn_eq hr⟩
  have h2 := cont_inv isCompact_Icc h.cont h.mono.injOn
  rw [him] at h2
  have h3 : ∀ t ∈ Icc a b, Function.invFunOn χ (Icc a b) (χ t) = t := fun t ht => h.mono.injOn (h1 _ (h.maps ht)).1 ht (h1 _ (h.maps ht)).2
  refine ⟨_, h2, fun x hx y hy hxy => (h.mono.lt_iff_lt (h1 x hx).1 (h1 y hy).1).1 (by rwa [(h1 x hx).2, (h1 y hy).2]), ?_, ?_, h1⟩
  · conv_lhs => rw [← h.left]
    exact h3 _ h.mL
  · conv_lhs => rw [← h.right]
    exact h3 _ h.mR

/-- **The last stage of a walk** which is in the half-plane near its end. -/
theorem walk_end {k : ℝ} {C S₀ : Set Sample} {b : Steps} {s : Side} {r : ℝ} {c : Outward} {ω : HField} {S A : Curve} {N : ℕ} {E : Set (Word × (Stage × HField))}
    (hW : Wlk k C b s r c (shift ω (s.θ * chi k)) ω S A N) (hE : AllIn E k s c) (hG : ∀ p ∈ E, StageGood k S₀ p.1 p.2.1 p.2.2)
    {t₀ : ℝ} (ht₀ : t₀ < 1) (hA : ∀ t ∈ Ioo t₀ 1, A.run t ∈ half) :
    ∃ f θ X w G T ζ, Plate f θ ∧ (∀ e, FarTame e f θ) ∧ StageGood k S₀ w X G ∧ G = shift (coordField hWin f θ (chi k) ω) (s.θ * chi k) ∧ T ∈ Ico (0 : ℝ) 1 ∧
      X.path.run 1 = pole ∧ ContinuousOn ζ (Icc 0 1) ∧ StrictMonoOn ζ (Icc 0 1) ∧ ζ 0 = T ∧ ζ 1 = 1 ∧ ∀ r ∈ Ico (0 : ℝ) 1, A.run (ζ r) = pt (f (stand X r)) := by
  obtain ⟨n, -, T, hT, hAt, hd, hS⟩ := hW.prev le_rfl zero_lt_one le_rfl hW.at_end
  rcases hS with ⟨hr, f₀, θ₀, q₀, κ, hq₀, hF, hm⟩ | ⟨-, f, θ, q, ξ, -, hL⟩
  swap
  · obtain ⟨v, hv1, hv2⟩ := exists_between (max_lt ht₀ hT.2)
    obtain ⟨y, hy, -⟩ := hL.real ⟨(le_max_right _ _).trans_lt hv1, hv2.le⟩ hv2
    have h1 := hA v ⟨(le_max_left _ _).trans_lt hv1, hv2⟩
    rw [hy] at h1
    exact (N7_3Fin.realPt_not_half y h1).elim
  obtain ⟨f, θ, Q, hQ, hpos, hfld⟩ := hW.pos hd hAt
  set X := (runOf k [ev s] c n).state.strand k s.θ with hX
  have hreg := hF.ok.reg
  have hi := N59_1Fin.inj_path hW.hk hF.pos hF.ok
  have hc : ContinuousOn (translate (r : ℂ) ∘ (c.state.chart ∘ (runOf k [ev s] c n).state.chart)) X.path.trace :=
    ((N5_2.continuous_translate _).comp_continuousOn hpos.fit.geo.cont).mono (N4_1.trace_path_subset hreg.gen)
  obtain ⟨ζ, hζ⟩ := N59_1Fin.map_param hW.simple hT.1 hT.2 le_rfl hc hi (N59_1Fin.reg_simple hreg hF.ok.pos) hm
  have hg := hG _ (hE n hd hr)
  dsimp only at hg
  have run : ∀ z : ℂ, 0 ≤ z.im → translate (r : ℂ) ((c.state.chart ∘ (runOf k [ev s] c n).state.chart) (pt z)) = pt (f z) := fun z hz => (hpos.eq z hz).symm
  have hend : X.path.run 1 = pole := by
    have h1 := hζ.run 1 ⟨zero_le_one, le_rfl⟩
    rw [hζ.one, show A.run 1 = pole from hW.finish] at h1
    have h2 : X.path.run 1 ∈ closure half := hg.upper ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    generalize X.path.run 1 = p at h1 h2
    induction p using OnePoint.rec with
    | infty => rfl
    | coe z =>
      have h3 : translate (r : ℂ) ((c.state.chart ∘ (runOf k [ev s] c n).state.chart) (pt z)) = pt (f z) := run z (N9_4Fin.mem_shut.1 h2)
      exact absurd (h1.trans h3).symm (OnePoint.coe_ne_infty _)
  refine ⟨f, θ, X, _, _, T, ζ, hpos.plate, hpos.tame, hg, ?_, hT, hend, hζ.cont, hζ.mono, hζ.zero, hζ.one, fun r' hr' => ?_⟩
  · rw [← hfld]
    exact N53_1Fin.coord_sh hpos.plate.hol hpos.plate.inj hpos.plate.up hpos.plate.lift.1 _ _ _
  · rw [hζ.run r' ⟨hr'.1, hr'.2.le⟩]
    show translate (r : ℂ) ((c.state.chart ∘ (runOf k [ev s] c n).state.chart) (X.path.run r')) = _
    rw [N62_8Fin.stand_pt hg hr']
    exact run _ (N62_8Fin.stand_up hg hr')

/-- **The heights near the end of a bank** which is the end of a walk. -/
theorem end_cbk {k : ℝ} {C S₀ : Set Sample} {b : Steps} {s : Side} {r : ℝ} {c : Outward} {ω : HField} {S A : Curve} {N : ℕ} {E : Set (Word × (Stage × HField))}
    (hW : Wlk k C b s r c (shift ω (s.θ * chi k)) ω S A N) (hE : AllIn E k s c) (hG : ∀ p ∈ E, StageGood k S₀ p.1 p.2.1 p.2.2) {u : ℂ} (hu : u ∈ H) {J : Curve}
    {a : ℝ → ℝ → ℝ} (B : Bnk u J a) {x p : ℝ} {χ : ℝ → ℝ} (hχ : Trk (coverOut u) J x 1 A p 1 χ) {t₀ : ℝ} (ht₀ : t₀ < 1)
    (hJ : ∀ t ∈ Ioo t₀ 1, coverOut u (J.run t) ∈ half) : ∀ᶠ t in 𝓝[<] 1, Cbk k u ω (reoff (cp J a) (offs k s 0)) t := by
  have hx1 : x < 1 := hχ.lt
  set x₀ := max x t₀ with hx₀
  have hx₀1 : x₀ < 1 := max_lt hx1 ht₀
  have hx₀I : x₀ ∈ Icc x 1 := ⟨le_max_left _ _, hx₀1.le⟩
  have hA : ∀ t ∈ Ioo (χ x₀) 1, A.run t ∈ half := fun t ht => by
    obtain ⟨v, hv, rfl⟩ := (hχ.sub hx₀I hχ.mR hx₀1).surjO (by rw [hχ.right]; exact ht)
    rw [hχ.run v ⟨hx₀I.1.trans hv.1.le, hv.2.le⟩]
    exact hJ v ⟨(le_max_right _ _).trans_lt hv.1, hv.2⟩
  have hχ1 : χ x₀ < 1 := by rw [← hχ.right]; exact hχ.mono hx₀I hχ.mR hx₀1
  obtain ⟨f, θ, X, w, G, T, ζ, hf, hft, hg, hGe, hT, hend, ζc, ζm, ζ0, ζ1, ζr⟩ := walk_end hW hE hG hχ1 hA
  -- the inverse clock of the stage
  have him : ζ '' Icc 0 1 = Icc T 1 := by
    refine Subset.antisymm ?_ (by rw [← ζ0]; conv_lhs => rw [← ζ1]
                                  exact intermediate_value_Icc zero_le_one ζc)
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨ζ0 ▸ ζm.monotoneOn ⟨le_rfl, zero_le_one⟩ hv hv.1, by conv_rhs => rw [← ζ1]
                                                                exact ζm.monotoneOn hv ⟨zero_le_one, le_rfl⟩ hv.2⟩
  set ψ := Function.invFunOn ζ (Icc 0 1) with hψ
  have i1 : ∀ v ∈ Icc T 1, ψ v ∈ Icc (0 : ℝ) 1 ∧ ζ (ψ v) = v := fun v hv => by
    rw [← him] at hv; exact ⟨Function.invFunOn_mem hv, Function.invFunOn_eq hv⟩
  have ψc : ContinuousOn ψ (Icc T 1) := by have := cont_inv isCompact_Icc ζc ζm.injOn; rwa [him] at this
  have ψm : StrictMonoOn ψ (Icc T 1) := fun v hv v' hv' h => (ζm.lt_iff_lt (i1 v hv).1 (i1 v' hv').1).1 (by rwa [(i1 v hv).2, (i1 v' hv').2])
  have hT1 : (1 : ℝ) ∈ Icc T 1 := ⟨hT.2.le, le_rfl⟩
  have ψ1 : ψ 1 = 1 := ζm.injOn (i1 1 hT1).1 ⟨zero_le_one, le_rfl⟩ ((i1 1 hT1).2.trans ζ1.symm)
  -- the first time
  obtain ⟨x₁, hx₁, hx₁T⟩ : ∃ x₁ ∈ Ioo x₀ 1, T ≤ χ x₁ := by
    obtain ⟨v, hv1, hv2⟩ := exists_between (max_lt hχ1 hT.2)
    obtain ⟨x₁, h1, h2⟩ := (hχ.sub hx₀I hχ.mR hx₀1).surjO (r := v) (by rw [hχ.right]; exact ⟨(le_max_left _ _).trans_lt hv1, hv2⟩)
    exact ⟨x₁, h1, by rw [h2]; exact ((le_max_right _ _).trans_lt hv1).le⟩
  have hsub : Icc x₁ 1 ⊆ Icc x 1 := Icc_subset_Icc (hx₀I.1.trans hx₁.1.le) le_rfl
  have hχT : MapsTo χ (Icc x₁ 1) (Icc T 1) := fun v hv => ⟨hx₁T.trans (hχ.mono.monotoneOn (hsub ⟨le_rfl, hx₁.2.le⟩) (hsub hv) hv.1), (hχ.maps (hsub hv)).2⟩
  set ρ := ψ ∘ χ with hρ
  have ρc : ContinuousOn ρ (Icc x₁ 1) := ψc.comp (hχ.cont.mono hsub) hχT
  have ρm : StrictMonoOn ρ (Icc x₁ 1) := fun v hv v' hv' h => ψm (hχT hv) (hχT hv') (hχ.mono (hsub hv) (hsub hv') h)
  have ρ1 : ρ 1 = 1 := by show ψ (χ 1) = 1; rw [hχ.right, ψ1]
  have h11 : (1 : ℝ) ∈ Icc x₁ 1 := ⟨hx₁.2.le, le_rfl⟩
  have ρI : ∀ t ∈ Ico x₁ 1, ρ t ∈ Ico (0 : ℝ) 1 := fun t ht =>
    ⟨(i1 _ (hχT ⟨ht.1, ht.2.le⟩)).1.1, by rw [← ρ1]; exact ρm ⟨ht.1, ht.2.le⟩ h11 ht.2⟩
  have hx₁0 : 0 ≤ x₁ := (hχ.inI (hsub ⟨le_rfl, hx₁.2.le⟩)).1
  have hs0 : N62_8Fin.stand X 0 = 0 := N62_8Fin.stand_zero hg
  have sec := N62_8Fin.stand_secants hg
  have hY : Go (stand X) (boundaryPassage k 0 X.path).arg := by
    refine ⟨N62_8Fin.stand_cont hg, hs0, to_inf ?_, sec.1, fun t ht => by rw [sec.2 t ht, hs0, sub_zero]⟩
    have h1 : Tendsto X.path.run (𝓝[<] 1) (𝓝 pole) := by
      rw [← hend]; exact ((N17_2Window.continuous_run X.path).tendsto 1).mono_left nhdsWithin_le_nhds
    refine h1.congr' ?_
    filter_upwards [Ico_mem_nhdsLT (zero_lt_one (α := ℝ))] with t ht using N62_8Fin.stand_pt hg ht
  have hJt : ∀ t ∈ Ico x₁ 1, t ∈ Ioo (0 : ℝ) 1 ∧ coverOut u (J.run t) ∈ half := fun t ht => by
    have h1 : t₀ < t := ((le_max_right _ _).trans_lt hx₁.1).trans_le ht.1
    exact ⟨⟨((hχ.inI hx₀I).1.trans_lt hx₁.1).trans_le ht.1, ht.2⟩, hJ t ⟨h1, ht.2⟩⟩
  refine inf_cbk hu B hf hft hY (N62_8Fin.stand_inj hg) (ρ := ρ) (t₀ := x₁) ⟨hx₁0, hx₁.2⟩ ρI (ρm.mono Ico_subset_Icc_self) (ρc.mono Ico_subset_Icc_self) ?_
    (fun t ht => ?_) (fun t ht => ⟨B.up hu (hJt t ht).1 (hJt t ht).2, N62_8Fin.stand_up hg (ρI t ht)⟩) fun v hv hvH => ?_
  · refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 := (ρc 1 h11).tendsto
      rw [ρ1] at h1
      refine h1.mono_left ?_
      rw [← nhdsWithin_Ico_eq_nhdsLT hx₁.2]
      exact nhdsWithin_mono _ Ico_subset_Icc_self
    · filter_upwards [Ico_mem_nhdsLT hx₁.2] with t ht using (ρI t ht).2
  · have ht' : t ∈ Icc x₁ 1 := ⟨ht.1, ht.2.le⟩
    have h1 := ζr (ρ t) (ρI t ht)
    rw [show ζ (ρ t) = χ t from (i1 _ (hχT ht')).2, hχ.run t (hsub ht')] at h1
    rw [B.cov_pos (Ioo_subset_Ico_self (hJt t ht).1), h1]; rfl
  · have h1 := hg.banked v hv (by rw [N62_8Fin.stand_pt hg ⟨hv.1.le, hv.2⟩]; exact ⟨_, hvH, rfl⟩)
    have h2 := N53_1Fin.up_banked (c := -(s.θ * chi k)) h1
    rw [hGe, N25_2Pin.shift_shift, add_neg_cancel, N25_2Pin.shift_zero] at h2
    have h3 : N53_1Fin.up (-(s.θ * chi k)) (boundaryPassage k 0 X.path) = ⟨Ioo 0 1, stand X, (boundaryPassage k 0 X.path).arg, offs k s 0⟩ := by
      show (⟨_, _, _, _⟩ : Passage) = _
      congr 1
      show -(0 : ℝ) * chi k + -(s.θ * chi k) = -s.θ * chi k + ((0 : ℤ) : ℝ) * _
      push_cast; ring
    rwa [h3] at h2

/-- **Near its end each bank has the heights of its colour, without extra turns.** -/
theorem ae_inf (hi : N66_3Fin.Inp) {K : ℝ} {w : Word} {u : ℂ} (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) : ∀ᵐ g ∂w.field K,
    ∀ s a, startingSecants (N64_5Fin.joined (fusedAt K w g u) s) a → Bnk u (N64_5Fin.joined (fusedAt K w g u) s) a → ∀ t₀ < 1,
      (∀ t ∈ Ioo t₀ 1, coverOut u ((N64_5Fin.joined (fusedAt K w g u) s).run t) ∈ half) →
      ∀ᶠ t in 𝓝[<] 1, Cbk (dual K) u (centeredOut (dual K) g) (reoff (cp (N64_5Fin.joined (fusedAt K w g u) s) a) (offs (dual K) s 0)) t := by
  have hk := N47_2Fin.dual_flowing hK.1
  obtain ⟨S₀, hS₀, -⟩ := N62_8Fin.exists_read_carrier hk.1
  obtain ⟨E, hE, hf, hG⟩ := N62_8Fin.stageStepD hk S₀ hS₀
  obtain ⟨hfam, -⟩ := N60_1Fin.family_ae hi.h47 hK hw hu
  have hwk := fun s : Side => (ae_ball_iff hfam.1).2 fun c hc => N65_4Fin.ae_walk hK.1 hS₀ hE hf hw (hfam.2.1 c hc) s
  filter_upwards [N65_4Fin.facts_ae hi hK hw hu, hwk .left, hwk .right] with g ⟨h, _⟩ hl hr s a ha B t₀ ht₀ hJ
  have hsm : ∀ c ∈ N60_1Fin.radialComparisons K w u, c.available K w g → ∀ s, (c.front K w g s).Simple := fun c hc hav s => by
    cases s
    · obtain ⟨_, _, hW, -⟩ := hl c hc hav; exact hW.simple
    · obtain ⟨_, _, hW, -⟩ := hr c hc hav; exact hW.simple
  obtain ⟨p, hp, -, ψ, -, k2, -⟩ := N65_4Fin.bank_split h.pos h.glue h.rooted h.inner s
  obtain ⟨c, hc, -, hav, x, hx, p', hp', ξ, hξ⟩ := N65_4Fin.old_front h hsm ((Fusion.side (fusedAt K w g u)).orient s) (v := 1 / 2) ⟨by norm_num, by norm_num⟩
  rw [show N65_3Fin.col (fusedAt K w g u) ((Fusion.side (fusedAt K w g u)).orient s) = s from N65_3Fin.orient_orient _ _] at hξ
  have hx1 : x < 1 := hx.2.trans (by norm_num)
  have k3 := k2.sub (x := x) (y := 1) ⟨hx.1.le, hx1.le⟩ k2.mR hx1
  rw [k2.right] at k3
  obtain ⟨χ, hχ⟩ := N65_4Fin.trk_div (J := coverOut u) hξ k3 fun _ _ => rfl
  cases s
  · obtain ⟨c', N, hW, hA⟩ := hl c hc hav
    exact end_cbk hW hA (fun p hp => (hG p hp).toStageGoodC.toStageGood) hu B hχ ht₀ hJ
  · obtain ⟨c', N, hW, hA⟩ := hr c hc hav
    exact end_cbk hW hA (fun p hp => (hG p hp).toStageGoodC.toStageGood) hu B hχ ht₀ hJ

end IGBlueprint.Lib.N66_1Fin
