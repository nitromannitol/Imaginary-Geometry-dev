import IGBlueprint.Lib.N65_3FinFit
import IGBlueprint.Lib.N43_2FinAsm
import IGBlueprint.Lib.N47_2FinSliLaw
import IGBlueprint.Lib.N63_7FinRot

/-!
# Node 65.3: the curves are put together (`JoinStep`)
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N65_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N60_4Fin (join_split run_cont part_start part_finish part_tr part_all part_map)
open IGBlueprint.Lib.N62_7Fin (exists_clocked Clocked)
open IGBlueprint.Lib.N47_2Fin (part_of mem0 mem1)

local notation "I" => unitInterval

variable {B : Curve} {Φ : SphereMap} {R : Passage}

/-- A piece of the image is the image of a piece. -/
theorem map_sub (hc : ContinuousOn Φ B.trace) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    ((B.part x y).map Φ).subarc (B.map Φ) := by
  have hF : ContinuousOn (fun s => Φ (B.run s)) I := hc.comp (run_cont B).continuousOn fun s hs => ⟨s, hs, rfl⟩
  obtain ⟨κ, hκ⟩ := exists_clocked hF
  have hs : Icc x y ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hx hy
  have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hx, hxy.trans hy⟩
  have hyI : y ∈ Icc (0 : ℝ) 1 := ⟨hx.trans hxy, hy⟩
  refine ⟨κ x, hκ.maps hxI, κ y, ⟨hκ.mono hxI hyI hxy, (hκ.maps hyI).2⟩, ?_⟩
  rw [part_map hx hxy hy hc]
  exact part_of (d := B.map Φ) (G := fun s => Φ (B.run s)) hxy (hκ.cont.mono hs) (hκ.mono.mono hs) fun t ht => hκ.run t (hs ht)

/-- **The ray in the clock of the curve.** -/
theorem pieces {β γ r : ℝ} (hβγ : β < γ) (hR : ContinuousOn R.pos (Icc β γ)) (hRi : InjOn R.pos (Icc β γ)) (hr : r ∈ Ioo (0 : ℝ) 1)
    (hc : ContinuousOn Φ B.trace) (h : (B.part 0 r).map Φ = R.piece β γ) :
    ∃ τ : ℝ → ℝ, τ 0 = β ∧ MonotoneOn τ (Icc 0 r) ∧ (∀ x ∈ Icc 0 r, τ x ∈ Icc β γ ∧ pt (R.pos (τ x)) = Φ (B.run x)) ∧
      ∀ x y, 0 ≤ x → x ≤ y → y ≤ r → (B.part x y).map Φ = R.piece (τ x) (τ y) := by
  have hr0 := hr.1
  have hd : 0 < γ - β := by linarith
  have mR : ∀ s ∈ Icc (0 : ℝ) 1, β + (γ - β) * s ∈ Icc β γ := fun s hs => N47_2Fin.aff_mem hβγ.le hs
  have mB : ∀ s ∈ Icc (0 : ℝ) 1, r * s ∈ I := fun s hs => ⟨mul_nonneg hr0.le hs.1, (mul_le_of_le_one_left hs.1 hr.2.le).trans hs.2⟩
  have hF : ContinuousOn (fun s => Φ (B.run (r * s))) (Icc 0 1) :=
    hc.comp ((run_cont B).comp (by fun_prop)).continuousOn fun s hs => ⟨_, mB s hs, rfl⟩
  have hG : ContinuousOn (fun s => pt (R.pos (β + (γ - β) * s))) (Icc 0 1) :=
    OnePoint.continuous_coe.comp_continuousOn (hR.comp (by fun_prop) mR)
  obtain ⟨κ, hκ⟩ := exists_clocked hF
  obtain ⟨ν, hν⟩ := exists_clocked hG
  have hC : (Curve.ofFun fun s => Φ (B.run (r * s))) = Curve.ofFun fun s => pt (R.pos (β + (γ - β) * s)) := by
    have h1 := part_map (A := B) (Φ := Φ) le_rfl hr0.le hr.2.le hc
    rw [h] at h1
    refine (h1.trans ?_).symm
    congr 1; funext s; congr 2; ring
  set C := Curve.ofFun fun s => pt (R.pos (β + (γ - β) * s)) with hCd
  have hκr : ∀ s ∈ Icc (0 : ℝ) 1, C.run (κ s) = Φ (B.run (r * s)) := fun s hs => by rw [← hC]; exact hκ.run s hs
  have hinj : InjOn (fun s => pt (R.pos (β + (γ - β) * s))) (Icc 0 1) := fun x hx y hy e => by
    have h1 := hRi (mR x hx) (mR y hy) (OnePoint.coe_injective e)
    exact mul_left_cancel₀ hd.ne' (add_left_cancel h1)
  have hν' : StrictMonoOn ν (Icc 0 1) := hν.strict fun a b ha hab hb =>
    ⟨b, ⟨hab.le, le_rfl⟩, fun e => hab.ne' (hinj ⟨ha.trans hab.le, hb⟩ ⟨ha, hab.le.trans hb⟩ e)⟩
  have hex : ∀ x ∈ Icc (0 : ℝ) 1, ∃ y ∈ Icc (0 : ℝ) 1, ν y = κ x := fun x hx => hν.surj (hκ.maps hx)
  choose! ρ ρm ρe using hex
  have ρmono : MonotoneOn ρ (Icc 0 1) := fun x hx y hy hxy => (hν'.le_iff_le (ρm x hx) (ρm y hy)).1 (by
    rw [ρe x hx, ρe y hy]; exact hκ.mono hx hy hxy)
  have ρ0 : ρ 0 = 0 := hν'.injOn (ρm 0 mem0) mem0 (by rw [ρe 0 mem0, hκ.zero, hν.zero])
  have hx1 : ∀ x ∈ Icc 0 r, x / r ∈ Icc (0 : ℝ) 1 := fun x hx => ⟨div_nonneg hx.1 hr0.le, (div_le_one hr0).2 hx.2⟩
  refine ⟨fun x => β + (γ - β) * ρ (x / r), by simp [ρ0], fun x hx y hy hxy => ?_, fun x hx => ⟨mR _ (ρm _ (hx1 x hx)), ?_⟩, fun x y h0 hxy hy => ?_⟩
  · have := ρmono (hx1 x hx) (hx1 y hy) (div_le_div_of_nonneg_right hxy hr0.le)
    dsimp only; nlinarith
  · have h1 := hν.run _ (ρm _ (hx1 x hx))
    have h2 := hκr _ (hx1 x hx)
    rw [ρe _ (hx1 x hx), ← hCd, h2, mul_div_cancel₀ _ hr0.ne'] at h1
    exact h1.symm
  · have hxI := hx1 x ⟨h0, hxy.trans hy⟩
    have hyI := hx1 y ⟨h0.trans hxy, hy⟩
    have hle : x / r ≤ y / r := div_le_div_of_nonneg_right hxy hr0.le
    have s1 : Icc (x / r) (y / r) ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hxI.1 hyI.2
    have s2 : Icc (ρ (x / r)) (ρ (y / r)) ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc (ρm _ hxI).1 (ρm _ hyI).2
    have e1 := part_of (d := C) (G := fun s => Φ (B.run (r * s))) hle (hκ.cont.mono s1) (hκ.mono.mono s1) fun t ht => hκr t (s1 ht)
    have e2 := part_of (d := C) (G := fun s => pt (R.pos (β + (γ - β) * s))) (ρmono hxI hyI hle) (hν.cont.mono s2) (hν.mono.mono s2)
      fun t ht => hν.run t (s2 ht)
    rw [ρe _ hxI, ρe _ hyI, e1] at e2
    rw [part_map h0 hxy (hy.trans hr.2.le) hc]
    refine Eq.trans ?_ (e2.trans ?_)
    · congr 1; funext s; congr 2; field_simp
    · show _ = Curve.ofFun fun u => pt (R.pos _)
      congr 1; funext s; congr 2; ring

/-- A piece of a curve inside another curve. -/
theorem trk_part {c D : Curve} {u v u' v' : ℝ} {χ : ℝ → ℝ} (h : N64_5Fin.Trk id c u v D u' v' χ) {x y : ℝ} (hx : x ∈ Icc u v) (hy : y ∈ Icc u v)
    (hxy : x ≤ y) : D.part (χ x) (χ y) = c.part x y := by
  have hs : Icc x y ⊆ Icc u v := Icc_subset_Icc hx.1 hy.2
  exact part_of (d := D) (G := c.run) hxy (h.cont.mono hs) (h.mono.monotoneOn.mono hs) fun t ht => h.run t (hs ht)

theorem lray_offset (d : Fusion) (s : Side) (i : ℕ) : (lray d s i).offset = -s.θ * chi (dual d.K) := by
  show -s.θ * (Seed.flow (dual d.K) 0 0).σ - ((0 : ℤ) : ℝ) * _ = _
  rw [Int.cast_zero, zero_mul, sub_zero]; rfl

/-- **The curves are put together.** -/
theorem joinStep : JoinStep := by
  intro d hK hw hu h hF hin hC hS e
  obtain ⟨f1, f2, f3, f4, f5, f6, r₁, hr₁, f7⟩ := hF e
  obtain ⟨i, hi, α, β, γ, hαβ, hβγ, ⟨t1, t2, t3, t4⟩, p, hp, r, hr, e1, e2⟩ := hC e
  set A := newPart d e with hA
  set B := rest d e with hB
  set Φ := coverOut d.u with hΦ
  have hJd : joined d ((Fusion.side d).orient e) = A.join B := by
    unfold joined; dsimp only; rw [orient_orient]; rfl
  have hJ : (A.join B).Simple := hJd ▸ (h.2.2.2.2.2.2.2.1.1 ((Fusion.side d).orient e)).1
  have ne : ∀ {c : Curve}, c.Simple → c.start ≠ c.finish := fun hc e' => zero_ne_one (hc mem0 mem1 e')
  obtain ⟨p₀, hp₀, χ, ψ, k1, k2⟩ := N64_5Fin.Trk.of_join (f2.trans f3.symm) (ne f1) (ne f4) hJ
  have hBc : ContinuousOn Φ B.trace := fun x hx =>
    (N59_2Fin.continuousAt_coverOut hu fun e' => f6 (e' ▸ hx)).continuousWithinAt
  have sR : Icc β γ ⊆ Icc α γ := Icc_subset_Icc_left hαβ.le
  obtain ⟨τ, τ0, τm, τr, τp⟩ := pieces hβγ (t2.mono sR) (t3.mono sR) hr hBc e2
  have hr' : min r r₁ ∈ Ioo (0 : ℝ) 1 := ⟨lt_min hr.1 hr₁.1, (min_le_left _ _).trans_lt hr.2⟩
  obtain ⟨a, b, ha, hab, hb, c, hc, c1, c2, n, n1, n2, n3, n4, n5⟩ := hS e _ hr'
  have hbr : b ≤ r := hb.trans (min_le_left _ _)
  have hb1 : b ≤ r₁ := hb.trans (min_le_right _ _)
  have hb0 : 0 < b := ha.trans hab
  have m0 : (0 : ℝ) ∈ Icc 0 r := ⟨le_rfl, hr.1.le⟩
  have ma : a ∈ Icc 0 r := ⟨ha.le, hab.le.trans hbr⟩
  have mb : b ∈ Icc 0 r := ⟨hb0.le, hbr⟩
  have hne : ∀ x ∈ Icc 0 b, ∀ y ∈ Icc 0 b, x < y → τ x < τ y := fun x hx y hy hxy =>
    (τm ⟨hx.1, hx.2.trans hbr⟩ ⟨hy.1, hy.2.trans hbr⟩ hxy.le).lt_of_ne fun e' => hxy.ne (f7 ⟨hx.1, hx.2.trans hb1⟩ ⟨hy.1, hy.2.trans hb1⟩ (by
      show Φ (B.run x) = Φ (B.run y)
      rw [← (τr x ⟨hx.1, hx.2.trans hbr⟩).2, ← (τr y ⟨hy.1, hy.2.trans hbr⟩).2, e']))
  have g1 : β < τ a := τ0 ▸ hne 0 ⟨le_rfl, hb0.le⟩ a ⟨ha.le, hab.le⟩ ha
  have g2 : τ a < τ b := hne a ⟨ha.le, hab.le⟩ b ⟨hb0.le, le_rfl⟩ hab
  have g3 : τ b ≤ γ := (τr b mb).1.2
  have sG : Icc α (τ b) ⊆ Icc α γ := Icc_subset_Icc_right g3
  have hbI : b ∈ Icc (0 : ℝ) 1 := ⟨hb0.le, hbr.trans hr.2.le⟩
  have q1 := trk_part k1 (Ioo_subset_Icc_self hp) mem1 hp.2.le
  have q2 := trk_part k2 mem0 hbI hb0.le
  rw [k1.right] at q1
  rw [k2.left] at q2
  have E0 : (B.part 0 b).map Φ = (lray d (col d e) i).piece β (τ b) := by rw [← τ0]; exact τp 0 b le_rfl hb0.le hbr
  have E1 : (B.part a b).map Φ = (lray d (col d e) i).piece (τ a) (τ b) := τp a b ha.le hab.le hbr
  have hv : pt ((lray d (col d e) i).pos β) = Φ (spotOf d e) := by
    have := (τr 0 m0).2
    rw [τ0] at this
    rw [this]; exact congrArg Φ f3
  rw [E1] at n4 n5
  refine ⟨hin e, i, 0, p₀, ?_⟩
  have e0 : (col d e).θ + ((0 : ℤ) : ℝ) * fullTurn = (col d e).θ := by simp
  rw [show (Fusion.side d).orient e = col d e from rfl, e0]
  rw [show joined d (col d e) = A.join B from hJd]
  refine ⟨hi, N43_2Fin.version (N63_7Fin.flow_of hK) (N47_2Fin.outerSteps_valid _ _) hi, k1.runR.trans f2, hp₀, α, β, τ b, hαβ, g1.trans g2,
    sG.trans t1, t2.mono sG, t3.mono sG, ⟨t4.1.mono fun q hq => ⟨sG hq.1, sG hq.2.1, hq.2.2⟩, fun q hq => t4.2 q ⟨sG hq.1, sG hq.2.1, hq.2.2⟩⟩,
    lray_offset d _ i, hv, χ p, ?_, ψ b, ?_, ?_, ?_, ?_, c, hc, c1, c2, τ a, ⟨g1, g2⟩, n, n1, n2, n3, n4, n5⟩
  · exact k1.mapsO hp
  · exact k2.mapsO ⟨hb0, hbr.trans_lt hr.2⟩
  · rw [q1]; exact e1
  · rw [q2]; exact E0
  · exact E0 ▸ map_sub hBc le_rfl hb0.le hbI.2

end IGBlueprint.Lib.N65_3Fin
