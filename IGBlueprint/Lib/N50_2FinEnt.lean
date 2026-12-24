import IGBlueprint.Lib.N50_2FinEtl
import IGBlueprint.Lib.N50_2FinEst
import IGBlueprint.Lib.N50_2FinEix
import IGBlueprint.Lib.N50_2FinEjn
import IGBlueprint.Lib.N62_5FinCor
import IGBlueprint.Lib.N48_3FinDry

/-!
# Node 50.2: `TailStep`

`tailStep : TailStep`. For a sequence of labels of the dense list which converges to `u` fast enough, almost surely the banks of the late labels have, seen
below, one common tail (`tails_ae`), and the stems from `u` and from the late labels merge close to `u` (`merge_half`). The curve `A g s` is the stem from `u`,
then the common tail from the shore (`glue`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N50_2Fin

namespace TailE

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_2Fin (Lnd Pl Wlk ae_wlk pas)
open IGBlueprint.Lib.N43_2Fin (Xr Lv)
open IGBlueprint.Lib.N36_2Fin (ang)

variable {k θ : ℝ} {b : Steps} {z w : ℂ} {h : HField}

/-- What is used of one ray. -/
structure One (k θ : ℝ) (b : Steps) (z : ℂ) (h : HField) : Prop where
  hz : z ∈ H
  wlk : ∃ q, Wlk z (halfRay k θ b z h) (halfPath k θ b z h) q
  rd : ∃ q φ E κ, Rd z (Xr k θ b z h) (Lv k θ b z h) (halfPath k θ b z h) q φ E κ
  term : (⟨k, θ, b, z, h⟩ : Arrival).regularHit → (pas ⟨k, θ, b, z, h⟩).terminalIndex (⟨k, θ, b, z, h⟩ : Arrival).x (⟨k, θ, b, z, h⟩ : Arrival).index
  jump : (⟨k, θ, b, z, h⟩ : Arrival).regularHit → (⟨k, θ, b, z, h⟩ : Arrival).jumpLaw
  pl : Pl z (halfRay k θ b z h)

theorem one_ae (hk : flowing k) (hb : b.valid) (hz : z ∈ H) : ∀ᵐ h ∂b.law, One k θ b z h := by
  filter_upwards [ae_wlk (θ := θ) hk hb hz, rd_ae (θ := θ) hk hb hz, N62_5Fin.ae_term (θ := θ) hk hb hz, N62_1Fin.jumps (θ := θ) hk hb hz,
    N62_5Fin.ae_pl (θ := θ) hk hb hz] with h a b c d e using ⟨hz, a, b, c, d, e⟩

/-- **Rays which merge land in the same way.** -/
theorem land_pair (hk : flowing k) (o : One k θ b z h) (o' : One k θ b w h) {S : Set ℂ} {s t : ℝ}
    (hM : Mrg (Xr k θ b z h) (Xr k θ b w h) (Lv k θ b z h) (Lv k θ b w h) S z w s t)
    (hd : (Passage.ray hWin z (halfRay k θ b z h) k θ).bankDeltas (Passage.ray hWin w (halfRay k θ b w h) k θ) (0 : Fld (hWin ⊓ hWin)) k θ θ)
    (hf : (halfPath k θ b z h).finish = (halfPath k θ b w h).finish) :
    let a : Arrival := ⟨k, θ, b, z, h⟩
    let a' : Arrival := ⟨k, θ, b, w, h⟩
    (a.regularHit ↔ a'.regularHit) ∧ (a.regularHit → a.marked a.index ∧ a'.marked a'.index ∧ a.index = a'.index) := by
  intro a a'
  obtain ⟨q, W⟩ := o.wlk
  obtain ⟨q', W'⟩ := o'.wlk
  have hx : a.x = a'.x := congrArg (fun p : Sph => (value p).re) hf
  have hiff : a.regularHit ↔ a'.regularHit :=
    ⟨fun r => ⟨⟨W'.clo, W'.open_sub, by rw [← hx]; exact hf.symm.trans r.1.2.2⟩, by rw [← hx]; exact r.2⟩,
      fun r => ⟨⟨W.clo, W.open_sub, by rw [hx]; exact hf.trans r.1.2.2⟩, by rw [hx]; exact r.2⟩⟩
  refine ⟨hiff, fun r => ⟨(o.jump r).1, (o'.jump (hiff.1 r)).1, ?_⟩⟩
  have r' := hiff.1 r
  have e1 : q = realPt a.x := W.finish.symm.trans r.1.2.2
  have e2 : q' = realPt a.x := W'.finish.symm.trans (by rw [hx]; exact r'.1.2.2)
  have t2 := o'.term r'
  change (pas a').terminalIndex a'.x a'.index at t2
  rw [← hx] at t2
  exact idx_eq (N43_1Fin.chi_pos hk) ((e1 ▸ W).lnd o.hz) ((e2 ▸ W').lnd o'.hz) o.pl o'.pl hM (by ext p; exact ⟨fun h => h.1, fun h => ⟨h, h⟩⟩) hd (o.term r) t2

/-- The heights of two rays of one field and one angle, on common arcs. -/
theorem delta_ae (hk : flowing k) (hb : b.valid) (hz : z ∈ H) (hw : w ∈ H) : ∀ᵐ h ∂b.law,
    (Passage.ray hWin z (halfRay k θ b z h) k θ).bankDeltas (Passage.ray hWin w (halfRay k θ b w h) k θ) (0 : Fld (hWin ⊓ hWin)) k θ θ := by
  have hP := N43_2Fin.isProb_law hk hb
  filter_upwards [IGBlueprint.n31_5 b.law hP k θ θ hk (.proper hWin b.mean) (.proper hWin b.mean) z w id id _ _
    (N48_3Fin.ordinary hk hb hz) (N48_3Fin.ordinary hk hb hw)] with h h1
  have h2 := h1.1
  rw [sub_self] at h2
  exact h2

theorem ang_eq (s : Side) : s.θ + π - π = ang s := by
  cases s <;> simp [Side.θ, ang, Side.sign, Side.select, neg_div]

end TailE

open TailE
open IGBlueprint IGBlueprint.Lib

/-- **The tails of the banks.** -/
theorem tailStep : TailStep := by
  intro hI K z u hK hz hu hn hE
  classical
  have hk : flowing (dual K) := N47_2Fin.dual_flowing hK.1
  have hbv : (Word.bare.outerSteps K).valid := N47_2Fin.outerSteps_valid K .bare
  have hzH : ∀ i, z i ∈ H := fun i => hz.1.1 (mem_range_self i)
  have hne0 : ∀ {v : ℂ}, v ∈ H → v ≠ 0 := fun {v} hv e => by
    have : 0 < v.im := hv
    rw [e] at this; simp at this
  obtain ⟨haH, hau⟩ := N62_7Fin.dual_seed hu
  set a : ℂ := -u⁻¹ with ha
  have ha0 : a ≠ 0 := hne0 haH
  -- the radii
  obtain ⟨R₀, hR₀, hR₀H⟩ := Metric.isOpen_iff.1 N1_1.isOpen_H a haH
  have hRH : closedBall a (R₀ / 2) ⊆ H := (closedBall_subset_ball (by linarith)).trans hR₀H
  have hinv : ContinuousAt (fun w : ℂ => -w⁻¹) a := (continuousAt_inv₀ ha0).neg
  have hrad : ∀ n : ℕ, ∃ r > 0, r ≤ R₀ / 2 ∧ ∀ w ∈ closedBall a r, -w⁻¹ ∈ ball u (1 / ((n : ℝ) + 1)) := fun n => by
    have h1 : ∀ᶠ w in 𝓝 a, -w⁻¹ ∈ ball u (1 / ((n : ℝ) + 1)) :=
      hinv.eventually (by show _ ∈ 𝓝 (-a⁻¹); rw [hau]; exact ball_mem_nhds u (by positivity))
    obtain ⟨r, hr, h2⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 h1
    exact ⟨min r (R₀ / 2), lt_min hr (by linarith), min_le_right _ _, fun w hw => h2 (closedBall_subset_closedBall (min_le_left _ _) hw)⟩
  choose r hr hrR hrb using hrad
  obtain ⟨ρ₁, hρ₁, h1⟩ := merge_half (a := a) hk hbv (S := range fun i => -(z i)⁻¹) (countable_range _)
    (by rintro _ ⟨i, rfl⟩; exact (N62_7Fin.dual_seed (hzH i)).1) (half_pos hR₀) hRH hr hrR
  obtain ⟨ρ₂, hρ₂, h2⟩ := tails_ae hI.h353 hK hz hu hn hE
  have hinv' : ContinuousAt (fun w : ℂ => -w⁻¹) u := (continuousAt_inv₀ (hne0 hu)).neg
  have hρ₃ : ∀ n : ℕ, ∃ ρ > 0, ∀ v, ‖v - u‖ < ρ → ‖-v⁻¹ - a‖ < ρ₁ n := fun n => by
    obtain ⟨ρ, hρ, h3⟩ := Metric.continuousAt_iff.1 hinv' (ρ₁ n) (hρ₁ n)
    exact ⟨ρ, hρ, fun v hv => by have := h3 (show dist v u < ρ by rwa [dist_eq_norm]); rwa [dist_eq_norm] at this⟩
  choose ρ₃ hρ₃ h3 using hρ₃
  -- the labels
  have hj : ∀ n : ℕ, ∃ i, ‖z i - u‖ < min (ρ₂ n) (ρ₃ n) := fun n => by
    obtain ⟨_, ⟨i, rfl⟩, h4⟩ := Metric.mem_closure_iff.1 (hz.1.2 hu) _ (lt_min (hρ₂ n) (hρ₃ n))
    exact ⟨i, by rwa [dist_comm, dist_eq_norm] at h4⟩
  choose j hj using hj
  have hju : ∀ n, z (j n) ≠ u := fun n e => hn ⟨_, e⟩
  obtain ⟨-, hT⟩ := h2 j fun n => (hj n).trans_le (min_le_left _ _)
  set v : ℕ → ℂ := fun n => -(z (j n))⁻¹ with hv
  have hvH : ∀ n, v n ∈ H := fun n => (N62_7Fin.dual_seed (hzH (j n))).1
  have hmerge := h1 v fun n => ⟨⟨j n, rfl⟩, fun e => hju n (by
      have h5 : -(v n)⁻¹ = -a⁻¹ := by rw [e]
      rwa [hau, show -(v n)⁻¹ = z (j n) from (N62_7Fin.dual_seed (hzH (j n))).2] at h5),
    h3 n _ ((hj n).trans_le (min_le_right _ _))⟩
  -- the facts of the rays, for the field below
  have hray : ∀ᵐ h ∂(Word.bare.outerSteps K).law,
      (∀ᶠ n in atTop, ∀ e : Side, ∃ s t, Mrg (N43_2Fin.Xr (dual K) (N36_2Fin.ang e) (Word.bare.outerSteps K) a h)
        (N43_2Fin.Xr (dual K) (N36_2Fin.ang e) (Word.bare.outerSteps K) (v n) h) (N43_2Fin.Lv (dual K) (N36_2Fin.ang e) (Word.bare.outerSteps K) a h)
        (N43_2Fin.Lv (dual K) (N36_2Fin.ang e) (Word.bare.outerSteps K) (v n) h) (closedBall a (r n)) a (v n) s t) ∧
      (∀ e : Side, One (dual K) (N36_2Fin.ang e) (Word.bare.outerSteps K) a h) ∧
      (∀ n, ∀ e : Side, One (dual K) (N36_2Fin.ang e) (Word.bare.outerSteps K) (v n) h) ∧
      ∀ n, ∀ e : Side, (Passage.ray hWin a (halfRay (dual K) (N36_2Fin.ang e) (Word.bare.outerSteps K) a h) (dual K) (N36_2Fin.ang e)).bankDeltas
        (Passage.ray hWin (v n) (halfRay (dual K) (N36_2Fin.ang e) (Word.bare.outerSteps K) (v n) h) (dual K) (N36_2Fin.ang e))
        (0 : Fld (hWin ⊓ hWin)) (dual K) (N36_2Fin.ang e) (N36_2Fin.ang e) :=
    hmerge.and ((ae_all_iff.2 fun e => one_ae hk hbv haH).and ((ae_all_iff.2 fun n => ae_all_iff.2 fun e => one_ae hk hbv (hvH n)).and
      (ae_all_iff.2 fun n => ae_all_iff.2 fun e => delta_ae hk hbv haH (hvH n))))
  rw [← N56_9Fin.out_law] at hray
  have hray' := ae_of_ae_map (N56_9Fin.meas_out (dual K)).aemeasurable hray
  refine ⟨fun g s => glue (outwardArrival K .bare u (s.θ + π) g).stem ((Classical.epsilon fun R => Tails K (fun n => z (j n)) g R) s), j, ?_⟩
  filter_upwards [hT, hray', ae_all_iff.2 fun i => N49_5Fin.lab_ae (hE i)] with g hTg ⟨g1, g2, g3, g4⟩ hL
  have hR : Tails K (fun n => z (j n)) g (Classical.epsilon fun R => Tails K (fun n => z (j n)) g R) := Classical.epsilon_spec hTg
  filter_upwards [hR, g1] with n t1 t2
  refine ⟨hju n, fun s => ?_⟩
  obtain ⟨q₀, hq₀, e1, e2⟩ := t1 s
  obtain ⟨s₁, t₁, hM⟩ := t2 s
  obtain ⟨-, b2, -⟩ := N49_5Fin.bank_map (hL (j n)) (hzH (j n)) s
  have o := g2 s
  have o' := g3 n s
  obtain ⟨q, φ, E, κ, hrd⟩ := o.rd
  obtain ⟨q', φ', E', κ', hrd'⟩ := o'.rd
  have ea : outwardArrival K .bare u (s.θ + π) g = ⟨dual K, N36_2Fin.ang s, Word.bare.outerSteps K, a, centeredOut (dual K) g⟩ := by
    unfold outwardArrival; rw [ang_eq]
  have eb : outwardArrival K .bare (z (j n)) (s.θ + π) g = ⟨dual K, N36_2Fin.ang s, Word.bare.outerSteps K, v n, centeredOut (dual K) g⟩ := by
    unfold outwardArrival; rw [ang_eq]
  have htail := tail_eq hrd hrd' hM
  have hfin : (halfPath (dual K) (N36_2Fin.ang s) (Word.bare.outerSteps K) a (centeredOut (dual K) g)).finish =
      (halfPath (dual K) (N36_2Fin.ang s) (Word.bare.outerSteps K) (v n) (centeredOut (dual K) g)).finish := by
    have := congrArg Curve.finish htail
    rwa [N60_4Fin.part_finish, N60_4Fin.part_finish] at this
  obtain ⟨l1, l2⟩ := land_pair hk o o' hM (g4 n s) hfin
  have hstem := (hL (j n)).stem s
  rw [eb] at hstem
  obtain ⟨qa, Wa⟩ := o.wlk
  have hbH : closedBall a (r n) ⊆ H := (closedBall_subset_closedBall (hrR n)).trans hRH
  have hvb : v n ∈ closedBall a (r n) := by
    have hP := (o'.wlk.choose_spec).fine
    have hbot := (N43_2Fin.trk_fine hP 0).choose.bot
    exact isClosed_closedBall.mem_of_tendsto hbot ((eventually_le_atBot t₁).mono fun x hx => hM.low' x hx)
  have hspec := glue_spec (Y := (N56_9Fin.geometricBanks K .bare (z (j n)) g s).map (coverOut (z (j n)))) (W := pt '' closedBall a (r n))
    (E := exchange) (O := pt '' ball u (1 / ((n : ℝ) + 1)))
    (by rw [Wa.start]; exact ⟨a, haH, rfl⟩) (by rw [Wa.finish]; exact Wa.front) Wa.open_sub hstem
    ⟨hrd.pos hM.hs hM.ne, hrd.lt_one hM.hs⟩ ⟨hrd'.pos hM.ht hM.ne', hrd'.lt_one hM.ht⟩ htail (image_mono hbH)
    (hrd.low hM.hs (mem_closedBall_self (hr n).le) hM.low) (hrd'.low hM.ht hvb hM.low') hq₀ e1 e2 b2
    N17_2Rev.continuous_exchange.continuousOn (by
      rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      rw [N33_1Fin.exchange_pt (hne0 (hbH hw))]
      exact ⟨_, hrb n w hw, rfl⟩)
  unfold markedMerge
  rw [ea, eb]
  obtain ⟨c1, c2, c3, c4⟩ := hspec
  exact ⟨c1.trans Wa.start, c2, c3, l1, l2, c4⟩

end IGBlueprint.Lib.N50_2Fin
