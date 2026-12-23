import IGBlueprint.Lib.N40_3FinRecDsk
import IGBlueprint.Lib.N27_5FinConH
import IGBlueprint.Lib.N27_5Closed
import IGBlueprint.Lib.N40_2RepLocal

/-!
# Node 40.3: arcs after a new tip, at a fixed state of a general word

`core`: let the ray `e` have a new tip at the time `s`, and let `a` be a general word at this tip without marks at the tip.
For almost every disk pair of `a`, every ray which continues `e` by the path of the pair, with a plane field that has the
disk field in its chart, has represented arcs right after `s`. This is the step in one fibre of `N27_5Fin.law_hits`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N40_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N27_5Fin
open IGBlueprint.Lib.N22_1Fin (Adm Leaves SamePast)
open IGBlueprint.Lib.N43_1Fin (Basis)
open IGBlueprint.Lib.N27_1Fin (phiL aC Logs phys kcap inest)
open IGBlueprint.Lib.N28_2Fin (arc)
open IGBlueprint.Lib.N29_1 (cutExteriorField)
open IGBlueprint.Lib.N30_2Fin (cell cell_subset)

variable {l : Sheet} {V N : Window} {m : ℤ} {p : Seed} {ι : Type} {q : ℕ → ℂ} {w : ι → Window × Window} {c : ℂ}
  {ρ : ℝ} {e : PlaneRay} {s : ℝ}

/-- A word whose weights have the sum of the seed, also after the turns. -/
structure Sums (p : Seed) (a : CircleWord) : Prop where
  legal : a.legal
  tot : ∑ i, a.ρ i = p.ρ
  off : ∑ i, a.ρ i * a.offset i = p.ρ * (2 * π)

/-- The ray `b` with the field `h` continues `e` at the time `s` by the disk pair `y`. -/
structure Cnt (p : Seed) (e : PlaneRay) (s : ℝ) (y : DiskPair) (b : PlaneRay) (h : PlaneField) : Prop where
  gen : b.generated
  past : SamePast b e s
  tip : ∀ v, y.1.tip v = (b.inward s).tip v
  cut : cutExteriorField p b s h = restrictField punctured y.2

theorem absolute_congr {a b : PlaneRay} {T : ℝ} (h : SamePast a b T) : a.absolute T = b.absolute T :=
  N40_2Rep.abs_congr h

theorem sums_one (w v ρ : ℝ) : (∑ i, (CircleWord.reciprocal w v ρ).ρ i = ρ) ∧
    ∑ i, (CircleWord.reciprocal w v ρ).ρ i * (CircleWord.reciprocal w v ρ).offset i = ρ * (2 * π) := by
  constructor
  · show ∑ i : Fin 1, ρ = ρ
    simp
  · show ∑ i : Fin 1, ρ * (2 * π * ((1 : ℤ) : ℝ)) = _
    simp

/-- **The arcs after a new tip**, at a fixed state. -/
theorem core [Countable ι] (hp : p.good) (hk : flowing p.q) {L : CircleWord → Measure DiskPair}
    (hL : DiskKernels p.q p.b p.C L) {a : CircleWord} (ha : Sums p a) (hoff : Off a) (he : e.generated) (hN : New e s)
    (haw : a.w = -e.U s) (hq : denseList N q) (hw : Basis (points N) w) (m : ℤ) (hcN : ball c ρ ⊆ points N)
    (hcl : closure (ball (c - l.z) ρ) ⊆ points V) (h0 : (0 : ℂ) ∉ ball (c - l.z) ρ) (hl : l.over (ballWin c ρ))
    (hmem : e.η s ∈ ball (c - l.z) ρ) (hlog : l.log (e.η s + l.z) = deck m (e.tipLog s)) :
    ∀ᵐ y ∂L a, ∀ (b : PlaneRay) (h : PlaneField), Cnt p e s y b h → Leaves V b → Adm p V (b.exitRay V) →
      ∀ r v, s < r → r < v → v ≤ b.exitTime V →
      (∀ y ∈ Ioc s v, b.η y ∈ ball (c - l.z) ρ ∧ b.η y ∉ b.trace s) → ∀ O' D : Set ℂ, IsOpen O' → IsOpen D →
      b.η r + l.z ∈ O' → (∀ y ∈ Icc r v, b.η y + l.z ∈ D) →
        HitsK (.flow p.q 0 0) 0 q w (sheetF p l m (ballWin c ρ) h) O' D (arc (fun y => b.η y + l.z) r v) := by
  have hS : ShortHelpers p.q := N27_5Closed.shortHelpers hk
  have hpb : points (ballWin c ρ) = ball c ρ := isOpen_ball.interior_eq
  have hsh : ∀ y, y ∈ ball c ρ ↔ y - l.z ∈ ball (c - l.z) ρ := fun y => by
    rw [mem_ball_iff_norm, mem_ball_iff_norm, sub_sub_sub_cancel_right]
  have hg : e.geometricTo s := he s
  -- the openings
  obtain ⟨o, o', h1, h2, h3, h4, h5, h6, c₀, hc₀, h7, h8⟩ := exists_opening2 (w := -e.U s) (x := e.X s) (ρ := p.ρ)
    hN.X hp.2 ha.legal haw hoff
  have hoa : o.a = e.lifted p.ρ s := by
    rw [h1]; show _ = CircleWord.reciprocal (-e.U s) (-(e.U s + e.X s)) p.ρ
    congr 1; ring
  have hsum : (∑ i, o.a.ρ i = p.ρ) ∧ ∑ i, o.a.ρ i * o.a.offset i = p.ρ * (2 * π) := by
    rw [h1]; exact sums_one _ _ _
  have hw' : o'.a.w = o.a.w := by rw [h4, h1, haw]; rfl
  have hcal : o'.calibration p.q p.b p.C = 0 := by
    refine calib_zero hw' h6 h5 h2 ?_ (by rw [hsum.1, h4]; exact ha.tot) (by rw [hsum.2, h4]; exact ha.off)
    exact N24_1Fin.calibration_zero hp h2 h3 (U := e.U s) (X := e.X s) ⟨hN.X.1.le, hN.X.2.le⟩ hoa
  have hstr : o'.a.strength p.q = o.a.strength p.q := by
    unfold CircleWord.strength CircleWord.total; rw [hsum.1, h4, ha.tot]
  obtain ⟨G, k₀, δ, ℓ₁, ℓ₂, ℓ₃, q₀, X, hsm, hB, hε⟩ := exists_tipO (V := V) (p := p) hN hg le_rfl hmem h0 hcl hoa h2 h3 hc₀ h7
  have Y : ∀ x > 0, TipO e s p V o o' G k₀ δ ℓ₁ ℓ₂ ℓ₃ x := fun x hx =>
    ⟨X x hx, hw', h6, h5, hcal, hstr, c₀, hc₀, h8, hsm⟩
  have X0 := X 1 one_pos
  have hmap : ∀ u ∈ H, chartMap e s o G u + l.z ∈ points (ballWin c ρ) := fun u hu => by
    rw [hpb, hsh, add_sub_cancel_right]; exact (cell_subset _ _ _ _ (hB.mapsTo hu)).1
  have hturn := log_turn X0.C X0.L (by rw [X0.w]; rfl) hg le_rfl hl hmap
    (by rw [hpb, hsh, add_sub_cancel_right]; exact hmem) hlog
  have hn : ∀ n : ℕ, (0 : ℝ) < n + 1 := fun n => by positivity
  have hfib : ∀ n : ℕ, ∀ᵐ y ∂L a, ∃ z, ChordQ p.q q w (fun u => chartMap e s o G u + l.z)
      (fun v => aC (e.trace s) ℓ₁ ℓ₂ ℓ₃ v + m * fullTurn) (n + 1) z ∧ Rdd p o G k₀ δ ℓ₃ (n + 1) y z := fun n => by
    have hA := X0.C.aC_lift X0.L
    have hmH : ∀ u ∈ points (mid ((n : ℝ) + 1) 1), u ∈ H := fun u hu => mid_up hu
    have hc := chord_hits hk hS (clMove hk) (X (n + 1) (hn n)) l.z (A := fun v => aC (e.trace s) ℓ₁ ℓ₂ ℓ₃ v + m * fullTurn)
      ((hA.1.mono hmH).add continuousOn_const) (fun u hu => by
        obtain ⟨a1, a2⟩ := hA.2 u (hmH u hu)
        refine ⟨a1, a2.trans ?_⟩
        congr 1
        unfold cis fullTurn
        push_cast
        rw [show ((aC (e.trace s) ℓ₁ ℓ₂ ℓ₃ u : ℂ) + m * (2 * π)) * Complex.I =
          aC (e.trace s) ℓ₁ ℓ₂ ℓ₃ u * Complex.I + m * (2 * π * Complex.I) by ring, Complex.exp_add,
          Complex.exp_int_mul_two_pi_mul_I, mul_one]) hq hw
      (fun u hu => hcN (hpb ▸ hmap u (hmH u hu)))
    have := (Y (n + 1) (hn n)).chord hp hL (Q := ChordQ p.q q w (fun u => chartMap e s o G u + l.z)
      (fun v => aC (e.trace s) ℓ₁ ℓ₂ ℓ₃ v + m * fullTurn) (n + 1)) hc
    rwa [h4] at this
  filter_upwards [ae_all_iff.2 hfib] with y hy b h hC hlv hA r v hsr hrv hv hst O' D hO' hD hr hrD
  have hsT : s ≤ b.exitTime V := (hsr.trans hrv).le.trans hv
  have hsp : SamePast b (b.exitRay V) (b.exitTime V) := SamePast.absolute b _
  have hexit : (b.exitRay V).exitTime V = b.exitTime V := N22_1Fin.exitTime_congr hsp hlv le_rfl
  have hη : ∀ u ≤ v, (b.exitRay V).η u = b.η u := fun u hu => (hsp.η (mem_Iic.2 (hu.trans hv))).symm
  have hx : (b.exitRay V).absolute s = e.absolute s := by
    rw [← absolute_congr hC.past]; exact (absolute_congr (hsp.mono hsT)).symm
  have hsv := hsr.trans hrv
  have key := hits_of_matched (U := ⊤) (x := (b.exitRay V, h)) hp (fun n => X (n + 1) (hn n)) hB hε hl
    (fun _ _ => mem_univ _) hturn hx hA (fun n => by
      obtain ⟨z, h9, h10⟩ := hy n
      exact ⟨z, h9, (Y (n + 1) (hn n)).matched hp hg le_rfl h10 hC.gen hlv hsT hC.past hC.tip hC.cut⟩)
    hsr hrv (hexit ▸ hv) (fun y hy' => by
      show (b.exitRay V).η y ∈ _ ∧ (b.exitRay V).η y ∉ (b.exitRay V).trace s
      rw [hη y hy'.2, ← (hsp.mono hsT).trace le_rfl]
      exact hst y hy') hO' hD (by show (b.exitRay V).η r + l.z ∈ O'; rw [hη r hrv.le]; exact hr)
    (fun y hy' => by show (b.exitRay V).η y + l.z ∈ D; rw [hη y hy'.2]; exact hrD y hy')
  have harc : arc (fun y => (b.exitRay V).η y + l.z) r v = arc (fun y => b.η y + l.z) r v := by
    refine N23_1Fin.ofFun_congr fun u => ?_
    show pt ((b.exitRay V).η (r + (v - r) * u) + l.z) = _
    rw [hη _ (by nlinarith [u.2.1, u.2.2])]
  exact harc ▸ key

end IGBlueprint.Lib.N40_3Fin
