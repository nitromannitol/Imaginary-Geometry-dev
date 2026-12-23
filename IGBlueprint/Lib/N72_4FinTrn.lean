import IGBlueprint.Lib.N72_4FinSen
import IGBlueprint.Lib.N72_4FinTrf
import IGBlueprint.Lib.N72_4FinRot
import IGBlueprint.Lib.N72_3FinRooTrn
import IGBlueprint.Lib.N72_3FinRooNeb
import IGBlueprint.Lib.N68_3FinRot
import IGBlueprint.Lib.N55_1FinAsm

/-!
# Node 72.4, `SeenStep`: from the plane to the disk

`seen_turn`: the property of the contacts does not see a turn of the disk and a constant. `seenC_of`: so it is enough to know it in the plane at the first
full turn of the ray (`PlSeen`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N72_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit Root hK0)
open IGBlueprint.Lib.N36_2Fin.Rad (rot)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N40_2Rep (turnA measurable_turnA turnA_turnA)

theorem cis_crc (w θ : ℝ) (z : ℂ) : cis (-θ) * crc (w + θ) z = crc w z := by
  unfold cis crc; rw [← Complex.exp_add]; congr 1; push_cast; ring

/-- The field in turns after a turn of the disk. -/
theorem dfl_rot (p : ConeProfile) (w θ d : ℝ) (g : DiskField) (s : Side) {x r : ℝ} (hr : r < 1/2) :
    dfl p (w + θ) (rot (-θ) d g) s (hb x r) = shift (dfl p w g s (hb x r)) (-(chi (dual p.K) + p.circular.strength p.K) * θ - d) := by
  have b := N36_2Fin.Rad.bij_turn (-θ)
  have hs : ∀ w', InjOn (crc w') (points (hb x r)) := fun w' => (crc_inj_ball w' x).mono fun z hz => by
    rw [mem_ball, dist_eq_norm]; exact (mem_hb.1 hz).2.trans hr
  have hm : ∀ w', MapsTo (crc w') (points (hb x r)) (points dWin) := fun w' z hz => by rw [N46_1Noise.dpts]; exact crc_H (mem_hb.1 hz).1
  have hd : ∀ w', DifferentiableOn ℂ (crc w') (points (hb x r)) := fun w' => (crc_diff w').differentiableOn
  have b1 : DifferentiableOn ℂ (fun z : ℂ => cis (-θ) * z) (points dWin) := by fun_prop
  have b2 : InjOn (fun z : ℂ => cis (-θ) * z) (points dWin) := b.2.injOn
  have b3 : MapsTo (fun z : ℂ => cis (-θ) * z) (points dWin) (points dWin) := b.2.mapsTo
  show pullAdd _ (crc (w + θ)) (aff p (w + θ) s) (-pullAdd dWin (fun z => cis (-θ) * z) (fun _ => d) g) = shift (pullAdd _ (crc w) (aff p w s) (-g)) _
  have e1 : -pullAdd dWin (fun z => cis (-θ) * z) (fun _ => d) g = pullAdd dWin (fun z => cis (-θ) * z) (fun _ => -d) (-g) := by
    rw [N34_5FinDsk.pull_neg b1 b2 b3 continuousOn_const]; simp only [neg_neg]
  rw [e1, N4_6FieldCompose.pullAdd_comp b1 b2 b3 continuousOn_const (hd _) (hs _) (hm _) (aff_cont p _ s).continuousOn]
  have h := N21_2Fin.pullAdd_shift (hd w) (hs w) (hm w) (aff_cont p w s).continuousOn 0 ((chi (dual p.K) + p.circular.strength p.K) * θ + d)
    (g' := fun z => aff p w s z - ((chi (dual p.K) + p.circular.strength p.K) * θ + d)) (fun z _ => rfl) (-g)
  rw [N25_2Pin.shift_zero] at h
  rw [show -(chi (dual p.K) + p.circular.strength p.K) * θ - d = 0 - ((chi (dual p.K) + p.circular.strength p.K) * θ + d) by ring, ← h]
  refine N21_2Fin.pullAdd_congr_window _ (fun z _ => cis_crc w θ z) fun z _ => ?_
  show -d + aff p (w + θ) s z = _
  unfold aff
  simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im]
  ring

/-- **The property does not see a turn.** -/
theorem seen_turn {p : ConeProfile} {T : GatePair → Set HField} {r r' : Radial} {g : DiskField} {θ d : ℝ} (hA : AllGen r.W)
    (hl : Tendsto r.tip atTop (𝓝 0)) (hW : r'.W = fun t => θ + r.W t) (h : SeenW p T (r, g)) : SeenW p T (r', rot (-θ) d g) := by
  intro Y Z q V hR s j hj hg t ht x hx hxt
  have h := h Y Z q V (N72_3Fin.Roo.root_turn hA hl hW hR) s j hj hg t ht x hx hxt
  refine ⟨h.1, fun ε hε => ?_⟩
  obtain ⟨g', G, ρ', c, φ, α, m, n, ρ, τ, a1, a2, a3, a4, a5, a6⟩ :=
    h.2 (min ε (1/2)) (lt_min hε (by norm_num))
  refine ⟨g', G, ρ', c + (chi (dual p.K) + p.circular.strength p.K) * θ + d, φ, α, m, n, ρ, τ, a1.trans_le (min_le_left _ _), a2, a3, a4, a5, ?_⟩
  have e : r'.W 0 = r.W 0 + θ := by rw [hW]; exact add_comm _ _
  show Match _ g' G x ρ' (shift (dfl p (r'.W 0) (rot (-θ) d g) s _) _) _ t φ α m n ρ τ
  rw [e, dfl_rot p _ θ d g s (a1.trans_le (min_le_right _ _)), N25_2Pin.shift_shift]
  convert a6 using 2
  ring

/-- The source in the plane whose first full turn is the collision. -/
def srcP (p : ConeProfile) : Seed := counterSource p.K p.c (p.b / Real.sqrt p.K)

/-- **The contacts at the first full turn of the plane ray.** That the path of the disk is good near its root (`Nr`) is known in the disk. -/
def PlSeen : Prop := ∀ p, Fit p → ∀ T : GatePair → Set HField, Typical (dual p.K) T → ∀ᵐ x ∂entrance ((srcP p).exteriorSeed p.K), ∀ t, 0 ≤ t →
  x.1.X t = fullTurn → (∀ s, 0 ≤ s → s < t → x.1.X s ≠ fullTurn) → N72_3Fin.Roo.Nr (x.1.inward t) → ∀ g : DiskField,
    reduceField ((srcP p).exteriorSeed p.K).r (restrictField punctured g) = x.1.rechart ((srcP p).exteriorSeed p.K) t x.2 → SeenW p T (x.1.inward t, g)

theorem src_facts {p : ConeProfile} (hp : Fit p) : ((srcP p).exteriorSeed p.K).q = p.K ∧ ((srcP p).exteriorSeed p.K).ρ = p.c ∧
    ((srcP p).exteriorSeed p.K).b = -p.b ∧ (srcP p).sector p.K ∧ (srcP p).r = p.r := by
  have hK := hK0 hp
  have hl : 0 < lam p.K := N17_1Fin.lam_pos hK
  have hr : (srcP p).r = (p.c + 2) * lam p.K := N55_1Fin.par_r hp.1.1
  have hs := Real.sqrt_pos.2 hK
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · show (srcP p).r / lam p.K - 2 = p.c
    rw [hr]; field_simp; ring
  · show -(p.b / Real.sqrt p.K) * Real.sqrt p.K = -p.b
    field_simp
  · have hq : (srcP p).q = dual p.K := rfl
    have hld : 0 < lam (dual p.K) := N17_1Fin.lam_pos (N17_1Fin.dual_pos' hK)
    refine ⟨hp.1.1, rfl, ⟨N17_1Fin.dual_pos' hK, ?_⟩, ?_⟩
    · show -2 < (p.c + 2) * lam p.K / lam (dual p.K) - 2
      have := div_pos (mul_pos (show 0 < p.c + 2 by linarith [N72_3Fin.low hp]) hl) hld
      linarith
    · rw [hr, hq, N72_3Fin.period_eq hK]
      have := N72_3Fin.crit_le hp
      unfold crit at this
      nlinarith
  · rw [hr]; unfold ConeProfile.c; field_simp; ring

/-- **From the plane to the disk.** -/
theorem seenC_of (h : PlSeen) : SeenCStep := by
  intro p hp w T hT
  obtain ⟨h1, h2, h3, h4, h5⟩ := src_facts hp
  set q := (srcP p).exteriorSeed p.K with hq
  have hc := N72_3Fin.low hp
  have hK := hK0 hp
  obtain ⟨w₀, hw⟩ := disk_of_plane (q := q) (N46_3Fin.ext_good h4) (by rw [h2, h1]; exact hp.2.2)
    (A := fun r m => ∀ g : DiskField, reduceField q.r (restrictField punctured g) = m → N72_3Fin.Roo.Nr r → SeenW p T (r, g))
    ((h p hp T hT).mono fun x hx t h1 h2 h3 g hg hN => hx t h1 h2 h3 hN g hg)
  rw [h1, h2, h3] at hw
  obtain ⟨d, hd⟩ := one_rot hK hc (-p.b) q.C p.C w₀ w
  have hN : ∀ᵐ u ∂one p w, N72_3Fin.Roo.Nr u.1 := one_ae_path hp (N72_3Fin.Roo.nearStep p.K p.c _ w hp.1.1 (N72_3Fin.crit_le hp) hp.2.2)
  unfold one at hN ⊢
  rw [hd] at hN ⊢
  have hm : AEMeasurable (fun x : DiskPair => (pth (w - w₀) x.1, rot (-(w - w₀)) d x.2)) (diskK p.K (-p.b) q.C (.reciprocal w₀ (w₀ - 2 * π) p.c)) := by
    exact (Measurable.prodMk (((N20_1R.measurable_Sh _).comp (measurable_turnA 1 _)).comp measurable_fst) ((N36_2Fin.Rad.meas_rot _ _).comp measurable_snd)).aemeasurable
  set F := fun x : DiskPair => (pth (w - w₀) x.1, rot (-(w - w₀)) d x.2) with hF
  set μ₀ := diskK p.K (-p.b) q.C (.reciprocal w₀ (w₀ - 2 * π) p.c)
  set F' := fun x : DiskPair => (turnA 1 (-(w - w₀)) (N20_1R.Sh (-(2 * π)) x.1), rot (w - w₀) (-d) x.2) with hF'
  have hFF : ∀ x, F' (F x) = x := fun x => by
    refine Prod.ext ?_ (N36_2Fin.Rad.rot_rot _ _ _)
    show turnA 1 (-(w - w₀)) (N20_1R.Sh (-(2 * π)) (N20_1R.Sh (2 * π) (turnA 1 (w - w₀) x.1))) = x.1
    rw [N20_1R.Sh_Sh, turnA_turnA, add_neg_cancel]
    exact N40_2Rep.turnA_zero _
  have hm' : Measurable F' := by
    refine Measurable.prodMk (((measurable_turnA 1 _).comp (N20_1R.measurable_Sh _)).comp measurable_fst) ((N36_2Fin.Rad.meas_rot _ _).comp measurable_snd)
  have e : (μ₀.map F).map F' = μ₀ := by
    rw [AEMeasurable.map_map_of_aemeasurable hm'.aemeasurable hm]
    rw [show F' ∘ F = id from funext hFF, Measure.map_id]
  have hw' : ∀ᵐ y ∂(μ₀.map F).map F', N72_3Fin.Roo.Nr y.1 → SeenW p T y := by
    rw [e]; exact hw.mono fun y hy => hy y.2 rfl
  filter_upwards [ae_of_ae_map hm'.aemeasurable hw', hN] with y h6 h7
  have hW : y.1.W = fun t => (w - w₀) + (F' y).1.W t := funext fun t => by
    show _ = (w - w₀) + (y.1.W t + -(w - w₀)); ring
  have hW' : (F' y).1.W = fun t => -(w - w₀) + y.1.W t := funext fun t => add_comm _ _
  have hA : AllGen (F' y).1.W := by rw [hW']; exact N68_3Fin.allGen_turn h7.gen _
  have hl := (h7.turn h7.gen hA hW' : N72_3Fin.Roo.Nr (F' y).1)
  have h8 := seen_turn (r' := y.1) (d := d) hA hl.lim hW (h6 hl)
  have e2 : rot (-(w - w₀)) d (F' y).2 = y.2 := by
    have := N36_2Fin.Rad.rot_rot (-(w - w₀)) (-d) y.2
    rwa [neg_neg, neg_neg] at this
  rw [e2] at h8
  exact h8

end IGBlueprint.Lib.N72_4Fin
