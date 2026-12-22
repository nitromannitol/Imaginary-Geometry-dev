import IGBlueprint.Lib.N43_3FinInnA
import IGBlueprint.Lib.N43_3FinInnB
import IGBlueprint.Lib.N43_3FinDefs
import IGBlueprint.Lib.N43_2FinChd
import IGBlueprint.Lib.N31_2FinG
import IGBlueprint.Lib.N5_2L

/-!
# Node 43.3: the first arc is simple

`inj_of_simple`: a raw curve without constant pieces is injective if its class is simple. `ray_inj`: the ray visits no point twice
and does not return to its seed. `ae_whole`: the curve of the ray is the class of an injective function on `[0, 1]`.
`innerStep`: the step `InnerStep`. No open input is used.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_1Fin IGBlueprint.Lib.N43_2Fin IGBlueprint.Lib.CurveMeas
open IGBlueprint.Lib.N25_6Fin (Alive)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

local notation "𝕀" => unitInterval

variable {k θ : ℝ} {b : Steps} {z : ℂ} {h : HField}

theorem inj_of_simple {p : RawCurve} (hs : (Curve.ofRaw p).Simple) (hn : ∀ a b : 𝕀, a < b → ∃ c ∈ Icc a b, p c ≠ p a) :
    Function.Injective p := by
  have hL : 0 < Curve.clock p 1 := by
    by_contra h0
    obtain ⟨c, -, h1⟩ := hn 0 1 (show (0 : ℝ) < 1 from one_pos)
    exact h1 (const_of_clock h0 c)
  have hr : ∀ u : 𝕀, (Curve.ofRaw p).run (N4_3Rep.Phi p u) = p u := fun u => by
    rw [N1_2.run_eq_rep]; exact N1_1.rep_ofRaw_Phi hL u
  have key : ∀ u v : 𝕀, u < v → p u ≠ p v := fun u v huv he => by
    have h1 : N4_3Rep.Phi p u = N4_3Rep.Phi p v :=
      Subtype.ext (hs (N4_3Rep.Phi p u).2 (N4_3Rep.Phi p v).2 (by rw [hr, hr, he]))
    obtain ⟨c, hc, h2⟩ := hn u v huv
    refine h2 (N4_3Rep.eq_of_Phi_eq p hL (le_antisymm ?_ (N4_3Rep.Phi_mono p hc.1)))
    rw [h1]; exact N4_3Rep.Phi_mono p hc.2
  intro u v he
  rcases lt_trichotomy u v with h1 | h1 | h1
  · exact absurd he (key u v h1)
  · exact h1
  · exact absurd he.symm (key v u h1)

/-- A path which is simple near each time and whose curve is simple is injective, and does not return to its start. -/
theorem trk_inj {x : ℝ → ℂ} {T : ℝ} (ht : Trk x z T) (hs : ht.crv.Simple) (hl : ∀ t ≤ T, N28_2Fin.LocArc x t) :
    InjOn x (Iic T) ∧ ∀ t ≤ T, x t ≠ z := by
  have hi : Function.Injective ht.raw := inj_of_simple hs fun a c hac => by
    by_contra hcon
    push Not at hcon
    have hac' : (a : ℝ) < c := hac
    have hm : ((a : ℝ) + c) / 2 ∈ 𝕀 := ⟨by linarith [a.2.1, c.2.1], by linarith [a.2.2, c.2.2]⟩
    obtain ⟨t, ht1, h1⟩ := Trk.exists_ti (T := T) hm (by linarith [a.2.1])
    obtain ⟨s, hs1, h2⟩ := Trk.exists_ti (T := T) c.2 (a.2.1.trans_lt hac')
    have hts : t < s := Trk.ti_lt_iff.1 (by rw [h1, h2]; linarith)
    obtain ⟨d, hd, -, h3⟩ := hl t ht1
    have hr1 : t < min (t + d) s := lt_min (by linarith) hts
    have hrT : min (t + d) s ≤ T := (min_le_right _ _).trans hs1
    have e : ∀ r ≤ T, (a : ℝ) ≤ Trk.ti T r → Trk.ti T r ≤ c → pt (x r) = ht.raw a := fun r hr h4 h5 => by
      rw [← ht.at_ti hr]
      have := hcon ⟨Trk.ti T r, Trk.ti_mem hr⟩ ⟨h4, h5⟩
      rw [← this, ← ex_coe]
    have e1 := e t ht1 (by rw [h1]; linarith) (by rw [h1]; linarith)
    have e2 := e _ hrT (by have := Trk.ti_lt (T := T) hr1; rw [h1] at this; linarith) (by
      rw [← h2]; exact Trk.ti_le (min_le_right _ _))
    have := h3 ⟨by linarith, by linarith⟩ ⟨by linarith, min_le_left _ _⟩ (OnePoint.coe_injective (e1.trans e2.symm))
    linarith
  have hx : ∀ u ∈ 𝕀, ∀ v ∈ 𝕀, ex ht.raw u = ex ht.raw v → u = v := fun u hu v hv he => by
    rw [show ex ht.raw u = ht.raw ⟨u, hu⟩ from ex_coe _ ⟨u, hu⟩, show ex ht.raw v = ht.raw ⟨v, hv⟩ from ex_coe _ ⟨v, hv⟩] at he
    exact congrArg Subtype.val (hi he)
  refine ⟨fun s hs' t ht' he => ?_, fun t ht' he => ?_⟩
  · have h1 := hx _ (Trk.ti_mem hs') _ (Trk.ti_mem ht') (by rw [ht.at_ti hs', ht.at_ti ht', he])
    exact le_antisymm (Trk.ti_le_iff.1 h1.le) (Trk.ti_le_iff.1 h1.ge)
  · have h1 := hx _ (Trk.ti_mem ht') _ ⟨le_rfl, zero_le_one⟩ (by rw [ht.at_ti ht', ht.at_zero, he])
    exact Trk.ti_pos.ne' h1

/-- **The ray visits no point twice** and does not return to its seed. -/
theorem ray_inj (hf : N28_2Fin.Fine (around hWin z) (halfRay k θ b z h))
    (hs : ∀ n, (Ray.code (around hWin z) (halfRay k θ b z h) n).Simple) :
    InjOn (Xr k θ b z h) (Lv k θ b z h) ∧ ∀ t ∈ Lv k θ b z h, Xr k θ b z h t ≠ z := by
  have h1 : ∀ n, InjOn (Xr k θ b z h) (Iic (Ray.endTime (around hWin z) (halfRay k θ b z h) n)) ∧
      ∀ t ≤ Ray.endTime (around hWin z) (halfRay k θ b z h) n, Xr k θ b z h t ≠ z := fun n => by
    obtain ⟨ht, he⟩ := trk_fine hf n
    refine trk_inj ht (he ▸ ?_) fun t ht => locArc_of_fine hf t ⟨n, ht⟩
    exact N15_8Fin.simple_univ (hs n) (N5_2L.translate_injective z) (N5_2.continuous_translate z)
  refine ⟨fun s ⟨n, hn⟩ t ⟨m, hm⟩ he => ?_, fun t ⟨n, hn⟩ => (h1 n).2 t hn⟩
  rcases le_total (Ray.endTime (around hWin z) (halfRay k θ b z h) n) (Ray.endTime (around hWin z) (halfRay k θ b z h) m) with h2 | h2
  · exact (h1 m).1 (hn.trans h2) hm he
  · exact (h1 n).1 hn (hm.trans h2) he

/-- The curve of a ray is the class of an injective function on `[0, 1]`. -/
structure Whole (z : ℂ) (c : Curve) (g : RawCurve) : Prop where
  eq : c = Curve.ofRaw g
  inj : Function.Injective g
  zero : g 0 = pt z
  one : g 1 ∈ frontier half
  mid : ∀ u : 𝕀, (u : ℝ) < 1 → g u ∈ half

theorem Whole.simple {c : Curve} {g : RawCurve} (h : Whole z c g) : c.Simple := h.eq ▸ N4_5B.simple_ofRaw h.inj

theorem Whole.open_sub {c : Curve} {g : RawCurve} (h : Whole z c g) : c.openTrace ⊆ half := by
  rintro _ ⟨s, hs, rfl⟩
  have h1 : c.run s ∈ range g := by
    rw [← N15_3G1Cut.trace_ofRaw g, ← h.eq]
    exact ⟨s, ⟨hs.1.le, hs.2.le⟩, rfl⟩
  obtain ⟨u, hu⟩ := h1
  rcases u.2.2.eq_or_lt with h2 | h2
  · exfalso
    have h3 : c.run 1 = g 1 := by
      show c.finish = _
      rw [h.eq, N4_3Rep.finish_ofRaw]
    have h4 : c.run s = c.run 1 := by rw [h3, ← hu]; congr 1; exact Subtype.ext h2
    exact hs.2.ne (h.simple ⟨hs.1.le, hs.2.le⟩ ⟨zero_le_one, le_rfl⟩ h4)
  · rw [← hu]; exact h.mid u h2

attribute [-instance] curveTopology in
theorem limit_unique {G : ℕ → Curve} {c d : Curve} (h : directedLimit atTop G c) (h' : directedLimit atTop G d) : c = d :=
  tendsto_nhds_unique ((directedLimit_iff _ _).1 h) ((directedLimit_iff _ _).1 h')

/-- **The curve of the ray as one injective function.** -/
theorem ae_whole (hk : flowing k) (hk' : k ≤ 8 / 3) (hb : b.valid) (hz : z ∈ H) :
    ∀ᵐ h ∂b.law, ∃ g, Whole z (halfPath k θ b z h) g := by
  filter_upwards [ae_level_simple (θ := θ) hk hk' hb hz, ae_fine_half (θ := θ) hk hb hz,
    landStep N31_2Fin.n31_2 k θ b z hk hb hz] with h h1 hf ⟨q, hq, hl⟩
  have hP := path_of_fine hf
  have hw := hf.walks
  obtain ⟨i1, i2⟩ := ray_inj hf h1
  have hd : ∀ t ∈ Lv k θ b z h, ∀ s ≤ t, s ∈ Lv k θ b z h := fun t ⟨n, hn⟩ s hs => ⟨n, hs.trans hn⟩
  obtain ⟨φ, E, hc⟩ := exists_clk hP.ne hP.op hd
  have hcont := whl_cont hP (trk_fine hf 0).choose.bot (lands_iff.1 hl) hd hc
  have hlim := limit_whole hc hd hcont (T := Ray.endTime (around hWin z) (halfRay k θ b z h)) (fun n => ⟨n, le_rfl⟩)
    (fun a ha => by
      obtain ⟨N, hN⟩ := hw.level ha
      exact eventually_atTop.2 ⟨N, fun n hn => hN.trans_le ((strictMono_nat_of_lt_succ hw.strict).monotone hn)⟩)
    (G := Ray.geometry hWin z (halfRay k θ b z h)) (trk_fine hf)
  have hhalf : ∀ t ∈ Lv k θ b z h, pt (Xr k θ b z h t) ∈ half := fun t ht => ⟨_, hP.maps ht, rfl⟩
  have hfr : ∀ y ∈ half, y ≠ q := fun y hy he => by
    rw [N17_2Far.isOpen_half.frontier_eq] at hq
    exact hq.2 (he ▸ hy)
  refine ⟨whole z (Xr k θ b z h) q φ hcont, ⟨?_, ?_, whl_zero, ?_, fun u hu => ?_⟩⟩
  · have h2 := Classical.epsilon_spec (p := fun c : Curve => directedLimit atTop (Ray.geometry hWin z (halfRay k θ b z h)) c) ⟨_, hlim⟩
    exact limit_unique h2 hlim
  · have key : ∀ u v : 𝕀, u < v → whl z (Xr k θ b z h) q φ u ≠ whl z (Xr k θ b z h) q φ v := fun u v huv he => by
      have huv' : (u : ℝ) < v := huv
      have hv0 : (0 : ℝ) < v := u.2.1.trans_lt huv'
      have hu1 : (u : ℝ) < 1 := huv'.trans_le v.2.2
      rcases u.2.1.eq_or_lt with h0 | h0
      · rw [← h0, whl_zero] at he
        rcases v.2.2.eq_or_lt with h3 | h3
        · rw [h3, whl_one] at he; exact hfr _ ⟨z, hz, rfl⟩ he
        · rw [whl_mid ⟨hv0, h3⟩] at he
          exact i2 _ (hc.maps ⟨hv0, h3⟩) (OnePoint.coe_injective he).symm
      · rw [whl_mid ⟨h0, hu1⟩] at he
        rcases v.2.2.eq_or_lt with h3 | h3
        · rw [h3, whl_one] at he; exact hfr _ (hhalf _ (hc.maps ⟨h0, hu1⟩)) he
        · rw [whl_mid ⟨hv0, h3⟩] at he
          have h4 := i1 (hc.maps ⟨h0, hu1⟩) (hc.maps ⟨hv0, h3⟩) (OnePoint.coe_injective he)
          exact huv'.ne (hc.mono.injOn ⟨h0, hu1⟩ ⟨hv0, h3⟩ h4)
    intro u v he
    rcases lt_trichotomy u v with h3 | h3 | h3
    · exact absurd he (key u v h3)
    · exact h3
    · exact absurd he.symm (key v u h3)
  · show whl z (Xr k θ b z h) q φ 1 ∈ _
    rw [whl_one]; exact hq
  · show whl z (Xr k θ b z h) q φ u ∈ _
    rcases u.2.1.eq_or_lt with h0 | h0
    · rw [← h0, whl_zero]; exact ⟨z, hz, rfl⟩
    · rw [whl_mid ⟨h0, hu⟩]; exact hhalf _ (hc.maps ⟨h0, hu⟩)

/-- **The first arc is simple** and stays in the half-plane before its landing. -/
theorem innerStep : InnerStep := by
  intro k θ b z hk0 hk2 hb hz
  filter_upwards [ae_whole (θ := θ) ⟨hk0, by linarith⟩ (by linarith) hb hz] with h ⟨g, hg⟩
  exact ⟨hg.simple, hg.open_sub⟩

end IGBlueprint.Lib.N43_3Fin
