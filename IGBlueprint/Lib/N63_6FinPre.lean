import IGBlueprint.Lib.N63_6FinIme
import IGBlueprint.Lib.N62_2FinEnd
import IGBlueprint.Lib.N43_4FinJrt

/-!
# Node 63.6: the codes of a sample

`ae_pre`: the curve of a ray up to a live time is a beginning of its closed path. `Rel`: the code in a chart, moved to the
half-plane, is a beginning of the path, and its end is outside of the window. `ae_rel`: this holds almost surely for a fixed chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N63_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_1Fin (codeO Conf imW Pair ratW ratW_basis RatIx Reads version_of pullW Trk)
open IGBlueprint.Lib.N43_2Fin
open IGBlueprint.Lib.N43_3Fin (whl_cont exists_clk limit_whole limit_unique crv_part)
open IGBlueprint.Lib.N62_4ChartLaw IGBlueprint.Lib.N62_4

variable {k θ : ℝ} {b : Steps} {z : ℂ}

/-- **The ray up to a live time is a beginning of its path.** -/
theorem ae_pre (hk : flowing k) (hb : b.valid) (hz : z ∈ H) :
    ∀ᵐ h ∂b.law, ∀ T ∈ Lv k θ b z h, ∀ x : Trk (Xr k θ b z h) z T, x.crv.Prefix (halfPath k θ b z h) := by
  filter_upwards [ae_fine_half (θ := θ) hk hb hz, landStep N31_2Fin.n31_2 k θ b z hk hb hz] with h hf ⟨q, hq, hl⟩
  have hP := path_of_fine hf
  have hw := hf.walks
  have hd : ∀ t ∈ Lv k θ b z h, ∀ s ≤ t, s ∈ Lv k θ b z h := fun t ⟨n, hn⟩ s hs => ⟨n, hs.trans hn⟩
  obtain ⟨φ, E, hc⟩ := exists_clk hP.ne hP.op hd
  have hcont := whl_cont hP (trk_fine hf 0).choose.bot (lands_iff.1 hl) hd hc
  have hlim := limit_whole hc hd hcont (T := Ray.endTime (around hWin z) (halfRay k θ b z h)) (fun n => ⟨n, le_rfl⟩)
    (fun a ha => by
      obtain ⟨N, hN⟩ := hw.level ha
      exact eventually_atTop.2 ⟨N, fun n hn => hN.trans_le ((strictMono_nat_of_lt_succ hw.strict).monotone hn)⟩)
    (G := Ray.geometry hWin z (halfRay k θ b z h)) (trk_fine hf)
  have he : halfPath k θ b z h = Curve.ofRaw (N43_3Fin.whole z (Xr k θ b z h) q φ hcont) :=
    limit_unique (Classical.epsilon_spec (p := fun c : Curve => directedLimit atTop (Ray.geometry hWin z (halfRay k θ b z h)) c)
      ⟨_, hlim⟩) hlim
  intro T hT x
  have hE := (hc.back _ hT).1
  have h3 := N43_1Fin.Trk.prefix_of_raw (N43_3Fin.whole z (N43_1Fin.pos hWin z (halfRay k θ b z h)) q φ hcont)
    (a := E T) ⟨hE.1.le, hE.2.le⟩
  have h4 := crv_part (z := z) hc hd hcont hT x
  rw [he]
  exact h4.symm ▸ h3

/-- The code in a chart, moved to the half-plane, is a beginning of `Q`, and its end is outside of the window. -/
def Rel (k c : ℝ) (o : Smp) (u : ℂ) (w : Window × Window) (h : HField) (Q : Curve) : Prop :=
  (cde k c o u w h).trace ⊆ pt '' closure (points w.2) ∧ (cde k c o u w h).finish ∉ pt '' points w.1 ∧
    ((cde k c o u w h).map (atInfinity (cq o u))).Prefix Q

theorem finish_mapK {f : SphereMap} {c : Curve} (hf : ContinuousOn f c.trace) : (c.map f).finish = f c.finish := by
  have h1 : IsCompact c.trace := (N9_8.isClosed_trace c).isCompact
  rw [N17_2Chart.map_eq h1 subset_rfl hf, N4_3Rep.finish_ofRaw, N17_2Chart.comp_apply]
  exact congrArg f (N17_2Chart.run_coe c 1).symm

/-- **The codes in a fixed chart.** -/
theorem ae_rel {u : ℂ} {o : Smp} (hk : flowing k) (hb : b.valid) (ho : o.2 ∈ ChartCodeGood)
    (hu : 0 < u.im) (h1 : ‖u‖ < 1) (hz : cf o u = z) :
    ∀ᵐ h ∂b.law, ∀ i : RatIx (points hWin), Complex.I ∈ points (ratW _ i).1 → closure (points (ratW _ i).2) ⊆ points (dw u) →
      Rel k (θ * chi k) o u (ratW _ i) h (halfPath k θ b z h) := by
  have hzH : z ∈ H := hz ▸ cf_up ho hu h1
  have hz' : cq o u Complex.I = z := by unfold cq; rw [af_I]; exact hz
  filter_upwards [ae_code (θ := θ) hk hb ho hu h1 hz', ae_pre (θ := θ) hk hb hzH] with h g1 g2 i i1 i2
  obtain ⟨g3, T, hT, -, g4, x, g5⟩ := g1 i i1 i2
  have hP := (ratW_basis (points hWin)).pair i
  have hc : ContinuousOn (atInfinity (cq o u)) (cde k (θ * chi k) o u (ratW (points hWin) i) h).trace :=
    ((N43_1Fin.contOn_atInfinity (dw u).isOpen (cq_hol ho).continuousOn).mono (image_mono i2)).mono g3
  refine ⟨g3, fun ⟨v, hv, e⟩ => g4 ?_, ?_⟩
  · have h2 := finish_mapK hc
    have h3 := g5 ▸ h2
    rw [crv_finish, ← e] at h3
    have h4 := OnePoint.coe_injective h3
    refine (congrArg (· ∈ points (imW (cq o u) (ratW (points hWin) i).1)) h4).mpr ?_
    obtain ⟨-, C⟩ := cq_conf (o := o) ho hu h1
    rw [C.homeo.symm.points_imW ((subset_closure.trans hP.ins.2).trans (subset_closure.trans i2))]
    exact ⟨v, hv, rfl⟩
  · have h2 := g2 T hT x
    exact (congrArg (fun c : Curve => c.Prefix (halfPath k θ b z h)) g5).mpr h2

end IGBlueprint.Lib.N63_6Fin
