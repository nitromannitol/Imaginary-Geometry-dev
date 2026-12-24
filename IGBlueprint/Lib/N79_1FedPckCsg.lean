import IGBlueprint.Lib.N79_1FedPckCst

/-!
# Node 79.1, the pocket theorem for constant data: assembly

`const_gates`. The excursion which begins (ends) at the contact is the beginning (the end) of a pocket, between two consecutive contacts with one ray. By `ae_corner` a line
from a point of the family meets the arc of this pocket, near the corner; by `foot_of` this gives a gate; its foot is the start of an excursion of this line, hence off the
null set.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N79_1Fed

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_3Fin (Good contacts contacts_compact contact_order)
open IGBlueprint.Lib.N62_6Fin
open IGBlueprint.Lib.N62_6Fin.Qk
open IGBlueprint.Lib.N62_7Fin (Clk)

variable {p : Pocket} {c d : Curve} {k c₀ φ v z Y ρ : ℝ} {σ : Side}

theorem not_shore_of_half {q : Sph} (h : q ∈ half) : q ∉ N5_3Fin.shore σ := fun hq => by
  rcases N5_3Fin.shore_cases hq with e | ⟨x, -, e⟩
  · rw [e] at h; obtain ⟨z, -, hz⟩ := h; exact OnePoint.coe_ne_infty _ hz
  · rw [e] at h; exact real_not_half _ h

/-- **The pocket after a contact.** -/
theorem pocket_after (hc : Good c) (hunb : (∃ a > 0, a ∈ Cts σ c) → ∀ R : ℝ, ∃ a > R, a ∈ Cts σ c) {u u₂ y : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (hy : 0 < σ.sign * y)
    (e : c.run u = realPt y) (h2 : u < u₂) (hexc : ∀ w ∈ Ioo u u₂, c.run w ∈ half) :
    ∃ p : Pocket, p.ofChord c ∧ p.side = σ ∧ p.first = u ∧ p.last < 1 := by
  have huc : u ∈ contacts σ c := ⟨Ioo_subset_Icc_self hu, by rw [mem_preimage, e]; exact mem_shore hy.le⟩
  have hord := contact_order (σ := σ) hc
  have e1 : σ.sign * |y| = y := by rw [← sign_abs' hy.le, ← mul_assoc, N6_6.sign_mul_self, one_mul]
  have hy0 : 0 < |y| := by rw [← sign_abs' hy.le]; exact hy
  obtain ⟨a, ha, w, hw, hwe⟩ := hunb ⟨|y|, hy0, by show realPt (σ.sign * |y|) ∈ c.trace; rw [e1, ← e]; exact ⟨u, Ioo_subset_Icc_self hu, rfl⟩⟩ |y|
  have ha0 : 0 < a := hy0.trans ha
  have hss : σ.sign * (σ.sign * a) = a := by rw [← mul_assoc, N6_6.sign_mul_self, one_mul]
  have hwc : w ∈ contacts σ c := ⟨hw, by rw [mem_preimage, hwe]; exact mem_shore (by rw [hss]; exact ha0.le)⟩
  have hw1 : w < 1 := lt_of_le_of_ne hw.2 fun h => by
    rw [h, show c.run 1 = pole from hc.2.2.1] at hwe; exact OnePoint.infty_ne_coe _ hwe
  have huw : u < w := by
    by_contra hn
    have h1 := hord.monotoneOn hwc huc (not_lt.1 hn)
    simp only [Function.comp, e, hwe] at h1
    refine absurd (N5_3Fin.height_abs ?_) (not_lt.2 h1)
    rwa [← sign_abs' (by rw [hss]; exact ha0.le : 0 ≤ σ.sign * (σ.sign * a)), hss]
  have hwu : u₂ ≤ w := by
    by_contra hn
    exact not_shore_of_half (hexc w ⟨huw, not_le.1 hn⟩) hwc.2
  obtain ⟨T, hT, hmin⟩ := ((contacts_compact σ c).inter_right isClosed_Ici : IsCompact (contacts σ c ∩ Ici u₂)).exists_isLeast ⟨w, hwc, hwu⟩
  have hTw := hmin ⟨hwc, hwu⟩
  obtain ⟨p, hp, hs, h3, h4⟩ := consec hc huc hT.1 (h2.trans_le hT.2) (hTw.trans_lt hw1) fun x hx hxc => by
    rcases lt_or_ge x u₂ with h | h
    · exact not_shore_of_half (hexc x ⟨hx.1, h⟩) hxc.2
    · exact absurd (hmin ⟨hxc, h⟩) (not_le.2 hx.2)
  exact ⟨p, hp, hs, h3, by rw [h4]; exact hTw.trans_lt hw1⟩

/-- **The pocket before a contact.** -/
theorem pocket_before (hc : Good c) {u u₁ y : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (hy : 0 < σ.sign * y)
    (e : c.run u = realPt y) (h0 : 0 ≤ u₁) (h1 : u₁ < u) (hexc : ∀ w ∈ Ioo u₁ u, c.run w ∈ half) :
    ∃ p : Pocket, p.ofChord c ∧ p.side = σ ∧ p.last = u := by
  have huc : u ∈ contacts σ c := ⟨Ioo_subset_Icc_self hu, by rw [mem_preimage, e]; exact mem_shore hy.le⟩
  obtain ⟨T, hT, hmax⟩ := ((contacts_compact σ c).inter_right isClosed_Iic : IsCompact (contacts σ c ∩ Iic u₁)).exists_isGreatest
    ⟨0, (N5_3Fin.end_contacts hc.2).1, h0⟩
  obtain ⟨p, hp, hs, -, h4⟩ := consec hc hT.1 huc (hT.2.trans_lt h1) hu.2 fun x hx hxc => by
    rcases le_or_gt x u₁ with h | h
    · exact absurd (hmax ⟨hxc, h⟩) (not_le.2 hx.1)
    · exact not_shore_of_half (hexc x ⟨h, hx.2⟩) hxc.2
  exact ⟨p, hp, hs, h4⟩

/-- A family of gates at the contact `Y` of the line `L`, at the time `τ`: for the excursions which begin and which end there. -/
def GatesAt {ι : Type} (L : ℝ → Sph) (T : Set Sph) (M : ι → ℝ → Sph) (N : Set ℝ) (x Y ρ τ : ℝ) : Prop :=
  (∀ τ₂ ∈ Ioc τ 1, (∀ u ∈ Ioo τ τ₂, L u ∈ half) → ∃ i f, f ∉ N ∧ 0 < (f - Y) * (Y - x) ∧ HasGate T (L '' Ioo τ τ₂) (M i) Y ρ f) ∧
  (∀ τ₁ ∈ Ico 0 τ, (∀ u ∈ Ioo τ₁ τ, L u ∈ half) → ∃ i f, f ∉ N ∧ (f - Y) * (Y - x) < 0 ∧ HasGate T (L '' Ioo τ₁ τ) (M i) Y ρ f)

/-- **The gates for constant data.** -/
theorem const_gates {ι : Type} [Countable ι] {e : ι → ℝ} (he : DenseRange e) (hk : flowing k) (hC : |c₀ + φ * chi k| < lam k) (v : ℝ) {N : Set ℝ} (hN : volume N = 0)
    (heN : ∀ i, e i ∉ N) :
    ∀ᵐ h ∂(two c₀ c₀).law, ∀ τ ∈ Ioo (0:ℝ) 1, ∀ Y : ℝ, ((two c₀ c₀).line k v φ h).run τ = realPt Y → ∀ ρ > 0,
      GatesAt ((two c₀ c₀).line k v φ h).run ((two c₀ c₀).line k v φ h).trace (fun i => ((two c₀ c₀).line k (e i) φ h).run) N v Y ρ τ := by
  filter_upwards [ae_corner he hk hC v, ae_line_cts hk hC v hN, ae_all_iff.2 fun i => ae_line_cts hk hC (e i) hN] with h H1 ⟨hc, H2⟩ H3
  set c := chd (two c₀ c₀) k v φ h with hcd
  have hL : (two c₀ c₀).line k v φ h = c.map (translate (v:ℂ)) := line_chd _ _ _ _ _
  obtain ⟨ψ, hψ, hψr⟩ := N62_7Fin.map_clock hc.1 (F := translate (v : ℂ)) (N5_2.continuous_translate _).continuousOn
  rw [← hL] at hψr
  have hψs := clk_strict (D := fun u => translate (v:ℂ) (c.run u)) hψ hψr fun a ha b hb e => hc.1 ha hb (trn_inj v e)
  have htr : ((two c₀ c₀).line k v φ h).trace = translate (v:ℂ) '' c.trace := by rw [hL]; exact trace_map' (N5_2.continuous_translate _).continuousOn
  have hψ0 : ψ 0 = 0 := by
    obtain ⟨u, hu, h0⟩ := hψ.surj (show (0:ℝ) ∈ Icc (0:ℝ) 1 from ⟨le_rfl, zero_le_one⟩)
    exact le_antisymm (h0 ▸ hψ.mono ⟨le_rfl, zero_le_one⟩ hu hu.1) (hψ.maps ⟨le_rfl, zero_le_one⟩).1
  have hψ1 : ψ 1 = 1 := by
    obtain ⟨u, hu, h0⟩ := hψ.surj (show (1:ℝ) ∈ Icc (0:ℝ) 1 from ⟨zero_le_one, le_rfl⟩)
    exact le_antisymm (hψ.maps ⟨zero_le_one, le_rfl⟩).2 (h0.symm.le.trans (hψ.mono hu ⟨zero_le_one, le_rfl⟩ hu.2))
  intro τ hτ Y hY ρ hρ
  obtain ⟨u, huI, rfl⟩ := hψ.surj (Ioo_subset_Icc_self hτ)
  have hu : u ∈ Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne huI.1 fun e => by rw [← e, hψ0] at hτ; exact lt_irrefl _ hτ.1,
    lt_of_le_of_ne huI.2 fun e => by rw [e, hψ1] at hτ; exact lt_irrefl _ hτ.2⟩
  have hcu : c.run u = realPt (Y - v) := by
    refine trn_inj v ?_
    rw [← hψr u huI, hY, trn_real, sub_add_cancel]
  have hy0 : Y - v ≠ 0 := fun e => by
    have h1 : c.run u = c.run 0 := by rw [hcu, e, show c.run 0 = pt 0 from hc.2.1]; simp [realPt]
    exact hu.1.ne' (hc.1 huI ⟨le_rfl, zero_le_one⟩ h1)
  obtain ⟨σ, hσ⟩ : ∃ s : Side, 0 < s.sign * (Y - v) := by
    rcases lt_or_gt_of_ne hy0 with h | h
    · exact ⟨.left, by simp only [Side.sign]; linarith⟩
    · exact ⟨.right, by simp only [Side.sign]; linarith⟩
  -- the ball, away from the part `J` of the curve
  have hUn : ∀ a b : ℝ, 0 ≤ a → b ≤ 1 → u ∉ Icc a b → (translate (v:ℂ) ⁻¹' (pt '' ball (Y:ℂ) ρ)) ∩ (c.run '' Icc a b)ᶜ ∈ 𝓝 (c.run u) := fun a b ha hb hn => by
    refine inter_mem ((N5_2.continuous_translate (v:ℂ)).continuousAt.preimage_mem_nhds ?_) ?_
    · rw [hcu, trn_real, sub_add_cancel]
      exact (OnePoint.isOpenMap_coe _ isOpen_ball).mem_nhds ⟨_, mem_ball_self hρ, rfl⟩
    · refine (isCompact_Icc.image (run_c c)).isClosed.isOpen_compl.mem_nhds ?_
      rintro ⟨w, hw, he⟩
      exact hn (hc.1 ⟨ha.trans hw.1, hw.2.trans hb⟩ huI he ▸ hw)
  -- the gate from the corner
  have main : ∀ p : Pocket, p.ofChord c → p.last < 1 → (c.run u = c.run p.first ∨ c.run u = c.run p.last) → ∀ a b : ℝ, 0 ≤ a → b ≤ 1 → u ∉ Icc a b →
      ∀ S : Set ℝ, (∀ r ∈ Ioo p.first p.last, r ∉ Icc a b → r ∈ S ∧ c.run r ∈ half) →
      ∃ i f, f ∉ N ∧ realPt (f - v) ∈ p.base ∧
        HasGate (translate (v:ℂ) '' c.trace) (translate (v:ℂ) '' (c.run '' S)) ((two c₀ c₀).line k (e i) φ h).run Y ρ f := by
    intro p hp hl hcor a b ha hb hn S hS
    obtain ⟨i, hib, t, ht, r, hr, hrt, hin, hfree⟩ := H1 p hp hl _ hcor _ (hUn a b ha hb hn)
    have h1 : r ∉ Icc a b := fun h2 => (hin t ⟨ht.1, le_rfl⟩).2 (by rw [hrt]; exact ⟨r, h2, rfl⟩)
    obtain ⟨hrS, hrh⟩ := hS r hr h1
    obtain ⟨hd, hcts⟩ := H3 i
    obtain ⟨f, hfb, hf, hg⟩ := corner_gate hd hp hib ht hrt hin hfree hrh (S := c.run '' S) ⟨r, hrS, rfl⟩ (Y := Y) (ρ := ρ) fun q hq => hq.1
    obtain ⟨χ, hχ, hχr⟩ := N62_7Fin.map_clock hd.1 (F := translate (e i : ℂ)) (N5_2.continuous_translate _).continuousOn
    rw [← line_chd] at hχr
    refine ⟨i, f, foot_off hd (heN i) (fun s => (hcts s).2) hf, hfb, hg.push hχ hχr ?_⟩
    rw [show (chd (two c₀ c₀) k (e i) φ h).run 1 = pole from hd.2.2.1]
    rintro ⟨w, -, hw⟩; exact OnePoint.coe_ne_infty _ hw
  have hsg : ∀ a : ℝ, 0 < σ.sign * a → σ.sign * a = |a| := fun a ha => sign_abs' ha.le
  have hprod : ∀ f, (f - Y) * (Y - v) = (σ.sign * (f - v) - σ.sign * (Y - v)) * (σ.sign * (Y - v)) := fun f => by
    have := N6_6.sign_mul_self σ
    linear_combination (-(f - Y) * (Y - v)) * this
  rw [htr]
  refine ⟨fun τ₂ hτ₂ hexc => ?_, fun τ₁ hτ₁ hexc => ?_⟩
  · obtain ⟨u₂, hu₂, rfl⟩ := hψ.surj ⟨hτ.1.le.trans hτ₂.1.le, hτ₂.2⟩
    have huu : u < u₂ := (hψs.lt_iff_lt huI hu₂).1 hτ₂.1
    have hex : ∀ w ∈ Ioo u u₂, c.run w ∈ half := fun w hw => by
      have hwI : w ∈ Icc (0:ℝ) 1 := ⟨huI.1.trans hw.1.le, hw.2.le.trans hu₂.2⟩
      have := hexc (ψ w) ⟨hψs huI hwI hw.1, hψs hwI hu₂ hw.2⟩
      rw [hψr w hwI] at this; exact (trn_half_iff v).1 this
    obtain ⟨p, hp, hs, h3, h4⟩ := pocket_after hc (H2 σ).1 hu hσ hcu huu hex
    obtain ⟨i, f, hfN, hfb, hg⟩ := main p hp h4 (.inl (by rw [h3])) u₂ 1 hu₂.1 le_rfl (fun h => not_lt.2 h.1 huu) (Ioo u u₂) fun r hr hrn => by
      have h5 : r < u₂ := not_le.1 fun h => hrn ⟨h, hr.2.le.trans hp.2.2.1⟩
      have h6 : r ∈ Ioo u u₂ := ⟨h3 ▸ hr.1, h5⟩
      exact ⟨h6, hex r h6⟩
    refine ⟨i, f, hfN, ?_, ?_⟩
    · obtain ⟨b1, b2, -⟩ := base_abs hc hp hfb
      rw [hs] at b1
      have b3 := b2 (Y - v) (by rw [h3]; exact hcu)
      rw [hprod, hsg _ b1, hsg _ hσ]
      exact mul_pos (sub_pos.2 b3) (abs_pos.2 hy0)
    · obtain ⟨a, t, g1, g2, g3, g4, g4', g5, g6, g7⟩ := hg
      refine ⟨a, t, g1, g2, g3, g4, g4', g5, ?_, g7⟩
      obtain ⟨_, ⟨r, hr, rfl⟩, hq⟩ := g6
      have hrI : r ∈ Icc (0:ℝ) 1 := ⟨huI.1.trans hr.1.le, hr.2.le.trans hu₂.2⟩
      exact ⟨ψ r, ⟨hψs huI hrI hr.1, hψs hrI hu₂ hr.2⟩, (hψr r hrI).trans hq⟩
  · obtain ⟨u₁, hu₁, rfl⟩ := hψ.surj ⟨hτ₁.1, hτ₁.2.le.trans hτ.2.le⟩
    have huu : u₁ < u := (hψs.lt_iff_lt hu₁ huI).1 hτ₁.2
    have hex : ∀ w ∈ Ioo u₁ u, c.run w ∈ half := fun w hw => by
      have hwI : w ∈ Icc (0:ℝ) 1 := ⟨hu₁.1.trans hw.1.le, hw.2.le.trans huI.2⟩
      have := hexc (ψ w) ⟨hψs hu₁ hwI hw.1, hψs hwI huI hw.2⟩
      rw [hψr w hwI] at this; exact (trn_half_iff v).1 this
    obtain ⟨p, hp, hs, h4⟩ := pocket_before hc hu hσ hcu hu₁.1 huu hex
    obtain ⟨i, f, hfN, hfb, hg⟩ := main p hp (by rw [h4]; exact hu.2) (.inr (by rw [h4])) 0 u₁ le_rfl hu₁.2 (fun h => not_lt.2 h.2 huu) (Ioo u₁ u) fun r hr hrn => by
      have h5 : u₁ < r := not_le.1 fun h => hrn ⟨hp.1.trans hr.1.le, h⟩
      have h6 : r ∈ Ioo u₁ u := ⟨h5, h4 ▸ hr.2⟩
      exact ⟨h6, hex r h6⟩
    refine ⟨i, f, hfN, ?_, ?_⟩
    · obtain ⟨b1, -, b2⟩ := base_abs hc hp hfb
      rw [hs] at b1
      have b3 := b2 (Y - v) (by rw [h4]; exact hcu)
      rw [hprod, hsg _ b1, hsg _ hσ]
      exact mul_neg_of_neg_of_pos (sub_neg.2 b3) (abs_pos.2 hy0)
    · obtain ⟨a, t, g1, g2, g3, g4, g4', g5, g6, g7⟩ := hg
      refine ⟨a, t, g1, g2, g3, g4, g4', g5, ?_, g7⟩
      obtain ⟨_, ⟨r, hr, rfl⟩, hq⟩ := g6
      have hrI : r ∈ Icc (0:ℝ) 1 := ⟨hu₁.1.trans hr.1.le, hr.2.le.trans huI.2⟩
      exact ⟨ψ r, ⟨hψs hu₁ hrI hr.1, hψs hrI huI hr.2⟩, (hψr r hrI).trans hq⟩

end IGBlueprint.Lib.N79_1Fed
