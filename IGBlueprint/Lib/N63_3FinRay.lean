import IGBlueprint.Lib.N50_2FinEst
import IGBlueprint.Lib.N50_2FinEmr
import IGBlueprint.Lib.N43_4FinPrC
import IGBlueprint.Lib.N61_4FinGrm
import IGBlueprint.Lib.N63_1FinCvd
import IGBlueprint.Lib.N47_2FinPieCel

/-!
# Node 63.3: a ray of the half-plane follows the curves of the list

`ray_cvd`: the closed path of the ray from any fixed seed is covered by the codes of the rays with the same angle from a dense list of seeds: a ray from a
near seed merges with it before any given time, and then the two rays are equal.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin.Pie (cds Ix)
open IGBlueprint.Lib.N43_1Fin (Basis Trk Reads codeO)
open IGBlueprint.Lib.N43_2Fin (Xr Lv)
open IGBlueprint.Lib.N43_3Fin (whl whl_mid)
open IGBlueprint.Lib.N36_2Fin (ang)
open IGBlueprint.Lib.N63_1Fin (Cvd subarc_trans subarc_of_prefix)
open IGBlueprint.Lib.N50_2Fin.TailE (Rd Mrg merge_half rd_ae mid)

local notation "𝕀" => unitInterval

/-- A piece of a longer piece. -/
theorem part_sub (c : Curve) {p r a b : ℝ} (hpa : p ≤ a) (hab : a ≤ b) (hbr : b ≤ r) (h0 : p < r) : (c.part a b).subarc (c.part p r) := by
  obtain ⟨κ, -, -, -, km, kmo, hk⟩ := N63_1Fin.sub_clock c p r
  have hd : 0 < r - p := sub_pos.2 h0
  have a0 : 0 ≤ (a - p) / (r - p) := div_nonneg (by linarith) hd.le
  have ab : (a - p) / (r - p) ≤ (b - p) / (r - p) := by gcongr
  have b1 : (b - p) / (r - p) ≤ 1 := (div_le_one hd).2 (by linarith)
  have hA : (a - p) / (r - p) ∈ 𝕀 := ⟨a0, ab.trans b1⟩
  have hB : (b - p) / (r - p) ∈ 𝕀 := ⟨a0.trans ab, b1⟩
  refine ⟨κ ((a - p) / (r - p)), km hA, κ ((b - p) / (r - p)), ⟨kmo hA hB ab, (km hB).2⟩, ?_⟩
  rw [hk _ _ a0 ab b1, mul_div_cancel₀ _ hd.ne', mul_div_cancel₀ _ hd.ne', add_sub_cancel, add_sub_cancel]

variable {k : ℝ} {b : Steps} {z : ℂ}

/-- The curve of the ray up to a live time is the first piece of the path. -/
theorem rd_crv {x : ℝ → ℂ} {J : Set ℝ} {c : Curve} {q : Sph} {φ E κ : ℝ → ℝ} (h : Rd z x J c q φ E κ) {T : ℝ} (hT : T ∈ J) (hk : Trk x z T) :
    hk.crv = c.part 0 (κ (E T)) := by
  have h1 := (h.clk.back T hT).1
  have h2 := h.part (u := 0) (w := E T) le_rfl h1.1.le h1.2.le
  rw [h.clo.zero] at h2
  rw [h2, N43_3Fin.crv_part h.clk h.down h.cont hT hk]
  refine (N17_2Chart.ofFun_eq fun u => ?_).symm
  have h3 : 0 + (E T - 0) * (u : ℝ) ∈ 𝕀 := ⟨by nlinarith [u.2.1, h1.1], by nlinarith [u.2.2, u.2.1, h1.1, h1.2]⟩
  show whl z x q φ (projIcc (0 : ℝ) 1 zero_le_one (0 + (E T - 0) * (u : ℝ)) : ℝ) = _
  rw [projIcc_of_mem zero_le_one h3]

/-- **The path of a ray follows the codes from a dense list.** -/
theorem ray_cvd (hk : flowing k) (hb : b.valid) (hz : z ∈ H) (e : Side) {ι : Type} [Countable ι] {q : ℕ → ℂ} (hq : denseList hWin q)
    {w : ι → Window × Window} (hw : Basis (points hWin) w) : ∀ᵐ h ∂b.law, Cvd (halfPath k (ang e) b z h) id (cds k (ang e) q w h) := by
  have hqH : ∀ j, q j ∈ H := fun j => hq.1 (mem_range_self j)
  obtain ⟨R, hR, hRH⟩ : ∃ R > 0, closedBall z R ⊆ H := Metric.nhds_basis_closedBall.mem_iff.1 (N29_7Fin.H_open.mem_nhds hz)
  have hr : ∀ n : ℕ, 0 < R / ((n : ℝ) + 1) := fun n => by positivity
  have hrR : ∀ n : ℕ, R / ((n : ℝ) + 1) ≤ R := fun n => div_le_self hR.le (by linarith [n.cast_nonneg (α := ℝ)])
  obtain ⟨ρ, hρ, h1⟩ := merge_half (a := z) hk hb (S := range q \ {z}) ((countable_range q).mono sdiff_subset) (fun x hx => hq.1 hx.1) hR hRH hr hrR
  have h2 : ∀ n, ∃ j, q j ≠ z ∧ ‖q j - z‖ < ρ n := fun n => by
    have ho : IsOpen (ball z (ρ n) ∩ {z}ᶜ ∩ H) := (isOpen_ball.inter isOpen_compl_singleton).inter N29_7Fin.H_open
    obtain ⟨p, ⟨p1, p2⟩, p3⟩ : (ball z (ρ n) ∩ {z}ᶜ ∩ H).Nonempty := by
      have h3 : ∀ᶠ p in 𝓝[≠] z, p ∈ ball z (ρ n) ∩ H := mem_nhdsWithin_of_mem_nhds (inter_mem (ball_mem_nhds z (hρ n)) (N29_7Fin.H_open.mem_nhds hz))
      obtain ⟨p, p1, p2⟩ := (h3.and self_mem_nhdsWithin).exists
      exact ⟨p, ⟨p1.1, p2⟩, p1.2⟩
    obtain ⟨_, hy, j, rfl⟩ := mem_closure_iff.1 (hq.2 p3) _ ho ⟨⟨p1, p2⟩, p3⟩
    exact ⟨j, hy.1.2, by simpa [dist_eq_norm] using hy.1.1⟩
  choose j hj1 hj2 using h2
  filter_upwards [h1 (fun n => q (j n)) fun n => ⟨⟨mem_range_self _, hj1 n⟩, hj1 n, hj2 n⟩, rd_ae (θ := ang e) hk hb hz,
    ae_all_iff.2 fun n => rd_ae (θ := ang e) hk hb (hqH (j n)), N43_2Fin.ae_fine_half (θ := ang e) hk hb hz,
    ae_all_iff.2 fun n => N43_2Fin.ae_fine_half (θ := ang e) hk hb (hqH (j n)),
    ae_all_iff.2 fun n => N43_4Fin.ae_reads (θ := ang e) hk hb (hqH (j n)) hw.pair] with h a1 ⟨q₀, φ, E, κ, a2⟩ a3 a4 a5 a6
  intro r u v h1 h2 h3 h4 _
  -- the times
  have hu0 : (0 : ℝ) < u := h1.trans h2
  have back : ∀ y ∈ Ioo (0 : ℝ) 1, ∃ t ∈ Lv k (ang e) b z h, κ (E t) = y := fun y hy => by
    obtain ⟨y', hy', e'⟩ := a2.clo.surj (Ioo_subset_Icc_self hy)
    have hI : y' ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨lt_of_le_of_ne hy'.1 fun h0 => ?_, lt_of_le_of_ne hy'.2 fun h0 => ?_⟩
      · rw [← h0, a2.clo.zero] at e'; exact hy.1.ne e'
      · rw [h0, a2.clo.one] at e'; exact hy.2.ne' e'
    exact ⟨φ y', a2.clk.maps hI, by rw [a2.clk.inv hI, e']⟩
  obtain ⟨t₁, ht₁, e₁⟩ := back u ⟨hu0, h3.trans h4⟩
  obtain ⟨t₂, ht₂, e₂⟩ := back v ⟨hu0.trans h3, h4⟩
  -- a time before with another position
  obtain ⟨t₀, h01, hne⟩ : ∃ t₀ ≤ t₁, Xr k (ang e) b z h t₀ ≠ z := by
    by_contra hcon
    push Not at hcon
    obtain ⟨y, hy, hy'⟩ := ((N61_4Fin.ray_moves a4 (a2.down _ ht₁ (t₁ - 1) (by linarith))).and (Ioo_mem_nhdsGT (show t₁ - 1 < t₁ by linarith))).exists
    exact hy ((hcon y hy'.2.le).trans (hcon _ (by linarith)).symm)
  have hd : 0 < dist (Xr k (ang e) b z h t₀) z := dist_pos.2 hne
  have h5 : ∀ᶠ n : ℕ in atTop, R / ((n : ℝ) + 1) < dist (Xr k (ang e) b z h t₀) z :=
    (tendsto_const_div_atTop_nhds_zero_nat R |>.comp (tendsto_add_atTop_nat 1) |>.congr fun n => by simp).eventually (gt_mem_nhds hd)
  obtain ⟨n, hn, hdn⟩ := (a1.and h5).exists
  obtain ⟨s, t, M⟩ := hn e
  have hst : s < t₀ := not_le.1 fun hh => absurd (mem_closedBall.1 (M.low t₀ hh)) (not_le.2 hdn)
  have hs1 : s < t₁ := hst.trans_le h01
  obtain ⟨T, hT, T', hT', c1, c2, f, hsT, f1, f2⟩ := M.far t₂ ht₂ t M.ht
  obtain ⟨q₁, φ', E', κ', b2⟩ := a3 n
  have hsT' : s < T := by
    have : t₁ < t₂ := by
      by_contra hh
      have h6 : κ (E t₂) ≤ κ (E t₁) := a2.clo.mono (Ioo_subset_Icc_self (a2.clk.back _ ht₂).1) (Ioo_subset_Icc_self (a2.clk.back _ ht₁).1)
        (a2.clk.mono_E ht₂ ht₁ (not_lt.1 hh))
      rw [e₁, e₂] at h6; exact h6.not_gt h3
    linarith
  have key := mid a2 b2 M.hs M.ht hT hT' hsT' c2 f f1 f2
  -- a window around the second ray
  have hTk : Trk (Xr k (ang e) b (q (j n)) h) (q (j n)) T' := N43_4Fin.trk_live (a5 n) hT'
  obtain ⟨g1, g2⟩ := N43_4Fin.trk_compact hTk
  have hKH : insert (q (j n)) (Xr k (ang e) b (q (j n)) h '' Iic T') ⊆ points hWin := by
    refine insert_subset (hqH _) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact (N43_2Fin.path_of_fine (a5 n)).maps (b2.down _ hT' _ hy)
  obtain ⟨l, l1, -⟩ := hw.ex _ (points hWin) g1 g2 hWin.isOpen hKH subset_rfl
  have hql : q (j n) ∈ points (w l).1 := l1 (mem_insert _ _)
  obtain ⟨S, hS, -, hS3, hS4, e3⟩ := a6 n l hql
  have hTS : T' < S := not_le.1 fun hh => hS3 (l1 (Or.inr ⟨S, hh, rfl⟩))
  refine ⟨⟨(j n, l), hql⟩, ?_⟩
  have e4 : cds k (ang e) q w h ⟨(j n, l), hql⟩ = (halfPath k (ang e) b (q (j n)) h).part 0 (κ' (E' S)) := e3.trans (rd_crv b2 hS hS4)
  rw [N1_1.map_id, e4]
  -- the clocks
  have m : ∀ {y y'}, y ∈ Lv k (ang e) b z h → y' ∈ Lv k (ang e) b z h → y ≤ y' → κ (E y) ≤ κ (E y') := fun hy hy' hh =>
    a2.clo.mono (Ioo_subset_Icc_self (a2.clk.back _ hy).1) (Ioo_subset_Icc_self (a2.clk.back _ hy').1) (a2.clk.mono_E hy hy' hh)
  have m' : ∀ {y y'}, y ∈ Lv k (ang e) b (q (j n)) h → y' ∈ Lv k (ang e) b (q (j n)) h → y ≤ y' → κ' (E' y) ≤ κ' (E' y') := fun hy hy' hh =>
    b2.clo.mono (Ioo_subset_Icc_self (b2.clk.back _ hy).1) (Ioo_subset_Icc_self (b2.clk.back _ hy').1) (b2.clk.mono_E hy hy' hh)
  have ht0 : 0 ≤ κ' (E' t) := (b2.clo.maps (Ioo_subset_Icc_self (b2.clk.back _ M.ht).1)).1
  have i1 : κ (E s) ≤ u := by rw [← e₁]; exact m M.hs ht₁ hs1.le
  have i2 : (v : ℝ) ≤ κ (E T) := by rw [← e₂]; exact m ht₂ hT c1.le
  refine subarc_trans (part_sub _ i1 h3.le i2 ((i1.trans_lt h3).trans_le i2)) ?_
  rw [key]
  have i3 : κ' (E' t) ≤ κ' (E' T') := m' M.ht hT' c2.le
  have i4 : κ' (E' T') ≤ κ' (E' S) := m' hT' hS hTS.le
  refine part_sub _ ht0 i3 i4 (lt_of_lt_of_le ?_ i4)
  refine lt_of_le_of_ne (ht0.trans i3) fun h0 => ?_
  -- the two clocks at the start
  have hx := b2.run hT'
  rw [← h0, b2.start] at hx
  have hx' := b2.run M.ht
  rw [le_antisymm (i3.trans h0.symm.le) ht0, b2.start] at hx'
  exact M.ne' (OnePoint.coe_injective hx').symm

end IGBlueprint.Lib.N63_3Fin
