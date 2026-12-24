import IGBlueprint.Lib.N72_4FinChwHit

/-!
# Node 72.4, part 3 (the chord world): the plane argument for one line

`cl_of`: a line from a point `ξ` of the base of a left pocket `p`, whose first contact with the chord `c` is off the closed left half-line, satisfies the clause `Cl`: it meets `c` first
at a time `v` between `p.first` and `p.last`, before that it has no real point left of the exit, and from there it follows `c` to infinity.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N72_4Fin.Mg

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N3_2 (heightOf)
open IGBlueprint.Lib.N5_2Fin
open IGBlueprint.Lib.N5_3Fin (contacts contact_order)
open IGBlueprint.Lib.N62_6Fin (Late Lk run_c time_of_sub)
open IGBlueprint.Lib.N62_6Fin.Qk (base_free base_cross range_trace)
open IGBlueprint.Lib.N65_1Fin

variable {k m h : ℝ} {p : Pocket} {c : Curve}

theorem good3 (hc : N4_5I.Good c) : N5_3Fin.Good c := ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1⟩

theorem base_neg (hp : p.ofChord c) (hs : p.side = .left) {y : ℝ} (hy : realPt y ∈ p.base) : y < 0 := by
  obtain ⟨ρ, hρ, e⟩ := base_point hp hy
  rw [hs] at e
  rw [← e]
  exact atReal_neg hp hs (show Side.left.sign * ρ < 0 by show -1 * ρ < 0; linarith)

/-- The base is right of the exit. -/
theorem base_gt (hc : N4_5I.Good c) (hp : p.ofChord c) (hs : p.side = .left) {y₁ y : ℝ} (he : c.run p.last = realPt y₁) (h1 : y₁ < 0) (hy : realPt y ∈ p.base) : y₁ < y := by
  have h3 : heightOf (realPt y) ∈ Ioo (heightOf (c.run p.first)) (heightOf (c.run p.last)) := N5_3Fin.height_base (good3 hc) hp hs ▸ mem_image_of_mem _ hy
  by_contra hn
  rw [he] at h3
  rcases (not_lt.1 hn).eq_or_lt with h4 | h4
  · rw [h4] at h3; exact lt_irrefl _ h3.2
  · exact lt_asymm h3.2 (N3_2.height_order h1.le h4)

/-- The base is left of the earlier contacts. -/
theorem base_lt (hc : N4_5I.Good c) (hp : p.ofChord c) (hs : p.side = .left) {t₁ y₁ y : ℝ} (ht : t₁ ∈ contacts .left c) (h1 : t₁ ≤ p.first) (he : c.run t₁ = realPt y₁)
    (hy : realPt y ∈ p.base) : y < y₁ := by
  have h3 : heightOf (realPt y) ∈ Ioo (heightOf (c.run p.first)) (heightOf (c.run p.last)) := N5_3Fin.height_base (good3 hc) hp hs ▸ mem_image_of_mem _ hy
  have h4 : heightOf (c.run t₁) ≤ heightOf (c.run p.first) := (contact_order (σ := .left) (good3 hc)).monotoneOn ht (N5_3Fin.left_contacts hp hs).1 h1
  rw [he] at h4
  by_contra hn
  rcases (not_lt.1 hn).eq_or_lt with h5 | h5
  · rw [← h5] at h3; linarith [h3.1]
  · linarith [N3_2.height_order (base_neg hp hs hy).le h5, h3.1]

theorem trn_real (ξ x : ℝ) : translate (ξ:ℂ) (realPt x) = realPt (x + ξ) := by
  show pt _ = pt _
  congr 1; push_cast; ring

/-- **The clause `Cl`.** -/
theorem cl_of (hk : 0 < k) (hm : 0 ≤ m) (h1 : -2 < h) (h2 : h < 0) {U : TestFamily} {F : HField} (hc : N4_5I.Good c) (hC : Cln m c)
    (hp : p.ofChord c) (hs : p.side = .left) (hl : p.last < 1) {y₀ y₁ : ℝ} (he : c.run p.last = realPt y₁) (hy : y₁ < 0) (h01 : y₀ ≤ y₁) {ξ : ℝ}
    (hb : realPt ξ ∈ p.base) (hξ : ξ < -m) (hL : Lok k m h U ξ c F) {O : Set Sph} {t : unitInterval} (t1 : translate (ξ:ℂ) ((gr k m h ξ F).rep t) ∈ range c.rep)
    (t2 : translate (ξ:ℂ) ((gr k m h ξ F).rep t) ∉ flk .left 0) (t3 : ∀ r : unitInterval, r < t → translate (ξ:ℂ) ((gr k m h ξ F).rep r) ∉ range c.rep)
    (t4 : ∀ r : unitInterval, r ≤ t → translate (ξ:ℂ) ((gr k m h ξ F).rep r) ∈ closure (onSphere p.dom) → translate (ξ:ℂ) ((gr k m h ξ F).rep r) ∈ O) :
    Cl k h m U c F O y₀ p.first p.last ξ := by
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := hL
  set d := gr k m h ξ F with hd
  have hr : ∀ t : unitInterval, d.run t = d.rep t := N17_2Chart.run_coe d
  have hct := N5_2.continuous_translate (ξ : ℂ)
  set γ : ℝ → Sph := fun r => translate (ξ:ℂ) (d.run r) with hγ
  have hγc : Continuous γ := hct.comp (run_c d)
  have hγi : InjOn γ (Icc 0 1) := fun x hx y hy e => l2 hx hy (N5_2L.translate_injective _ e)
  have hγr : ∀ r (hrI : r ∈ unitInterval), γ r = translate (ξ:ℂ) (d.rep ⟨r, hrI⟩) := fun r hrI => congrArg (translate (ξ:ℂ)) (hr ⟨r, hrI⟩)
  have hγt : γ t = translate (ξ:ℂ) (d.rep t) := congrArg (translate (ξ:ℂ)) (hr t)
  have hγ0 : γ 0 = realPt ξ := by
    show translate (ξ:ℂ) (d.run 0) = _
    rw [l3, show pt (0:ℂ) = realPt 0 by simp [realPt], trn_real, zero_add]
  have hin : ∀ r ∈ unitInterval, γ r ∈ closure half := fun s hs => N5_2L.translate_closure (Complex.ofReal_im ξ) (l4 ⟨s, hs, rfl⟩)
  have hav : ∀ r ∈ Ico (0:ℝ) t, γ r ∉ c.trace := fun r hr' => by
    have hrI : r ∈ unitInterval := ⟨hr'.1, hr'.2.le.trans t.2.2⟩
    rw [hγr r hrI, range_trace]; exact t3 ⟨r, hrI⟩ hr'.2
  have htc : γ t ∈ c.trace := by rw [hγt, range_trace]; exact t1
  have h6 := hits_bank (D := γ) hp hγc.continuousOn (hγ0 ▸ hb) hin t.2 hav htc (by rw [hs, hγt]; exact t2)
  rw [hp.2.2.2.2.2.2.2.1] at h6
  obtain ⟨v, hv, hve⟩ := N5_2.exists_of_mem_openTrace_part c hp.1 hp.2.1 hp.2.2.1 (ends_closure hp).2.2 h6
  have hvI : v ∈ Icc (0:ℝ) 1 := ⟨hp.1.trans hv.1.le, hv.2.le.trans hp.2.2.1⟩
  have hvh := arc_half hc hC hm hp hs v hv
  have hst : ∀ r ∈ Icc (0:ℝ) t, γ r ∈ closure (onSphere p.dom) := fun r hr' =>
    stay hp hγc.continuousOn (hγ0 ▸ hb) hin ⟨hr'.1, hr'.2.trans t.2.2⟩ fun u hu => hav u ⟨hu.1, hu.2.trans_le hr'.2⟩
  have ht0 : (0:ℝ) < t := by
    refine lt_of_le_of_ne t.2.1 fun e => disjoint_left.1 hp.2.2.2.2.2.2.1 hb ?_
    rw [← hγ0, e]; exact htc
  have hpl : translate (ξ:ℂ) pole = pole := rfl
  -- the clock of the moved line
  obtain ⟨φ, g1, -, g3, g4, g5⟩ := N62_6Fin.trn_clock l2 ξ
  have hDs := N62_6Fin.simple_trn l2 (ξ:ℂ)
  have hd1 : d.run 1 = pole := l6 ⟨φ t, g1 t t.2, by rw [g4 t t.2]; exact htc⟩
  have hγ1 : γ 1 = pole := by show translate (ξ:ℂ) (d.run 1) = _; rw [hd1, hpl]
  have ht1 : (t:ℝ) < 1 := by
    refine lt_of_le_of_ne t.2.2 fun e => half_rl hvh ?_
    rw [hve, e, hγ1]; exact mem_insert _ _
  have hφm : ∀ u ∈ Icc (0:ℝ) 1, ∀ w ∈ Icc (0:ℝ) 1, u ≤ w → φ u ≤ φ w := by
    intro u hu w hw huw
    have h7 : (d.map (translate (ξ:ℂ))).run (φ u) ∈ (d.map (translate (ξ:ℂ))).run '' Icc 0 (φ w) := by
      rw [g5 w hw, g4 u hu]; exact ⟨_, ⟨u, ⟨hu.1, huw⟩, rfl⟩, rfl⟩
    obtain ⟨x, hx, hxe⟩ := h7
    rw [← hDs ⟨hx.1, hx.2.trans (g1 w hw).2⟩ (g1 u hu) hxe]; exact hx.2
  have hφ1 : φ t < 1 := by
    refine lt_of_le_of_ne (g1 t t.2).2 fun e => ?_
    have h7 : (d.map (translate (ξ:ℂ))).run 1 = γ 1 := N6_3Fin.map_finish_of (N5_2.continuous_translate _) _
    have h8 := g4 t t.2
    rw [e, h7] at h8
    exact ht1.ne' (hγi ⟨zero_le_one, le_rfl⟩ t.2 h8)
  have hsub : ∀ r ∈ Icc (t:ℝ) 1, γ r ∈ c.trace := fun r hr' => by
    have hrI : r ∈ Icc (0:ℝ) 1 := ⟨t.2.1.trans hr'.1, hr'.2⟩
    have h7 := l5.stay ⟨(g1 t t.2).1, hφ1⟩ (by rw [g4 t t.2]; exact htc) ⟨hφm t t.2 r hrI hr'.1, (g1 r hrI).2⟩
    rwa [g4 r hrI] at h7
  have hc1 : c.run 1 = pole := hc.2.2.1
  obtain ⟨w, hw, hLk⟩ := time_of_sub (L := c) hγc.continuousOn (hγi.mono (Icc_subset_Icc_left t.2.1)) ht1 hc.1 hsub hvI hve.symm (Or.inr (hγ1.trans hc1.symm))
  have hw1 : w = 1 := hc.1 hw ⟨zero_le_one, le_rfl⟩ (hLk.top.symm.trans (hγ1.trans hc1.symm))
  subst hw1
  refine ⟨hξ, lin k m h ξ, d, t, v, lin_ready hk hm h1 h2 hξ, l1, rfl, lin_fla hk hm hξ, l2, l3, l4, ⟨ht0, ht1⟩, hv, hav, fun r hr' => ?_, fun r hr' y hye => ?_, fun τ hτ => ?_⟩
  · have hrI : r ∈ unitInterval := ⟨hr'.1, hr'.2.trans t.2.2⟩
    have h7 := t4 ⟨r, hrI⟩ hr'.2
    rw [← hγr r hrI] at h7
    exact h7 (hst r hr')
  · have hye' : γ r = realPt y := hye
    rcases N6_6Region.closed_cases hp (hst r hr') with h7 | h7 | h7
    · have h8 := (N6_6Region.dom_in hp h7).1
      rw [hye'] at h8
      exact absurd (Or.inr ⟨(y:ℂ), Complex.ofReal_im y, rfl⟩) (half_rl h8)
    · rw [hye'] at h7; exact h01.trans_lt (base_gt hc hp hs he hy h7)
    · exfalso
      obtain ⟨u, hu, hue⟩ := h7
      rcases hr'.2.eq_or_lt with h8 | h8
      · refine half_rl hvh ?_
        rw [hve, ← h8, hye']; exact Or.inr ⟨(y:ℂ), Complex.ofReal_im y, rfl⟩
      · exact hav r ⟨hr'.1, h8⟩ ⟨u, ⟨hp.1.trans hu.1, hu.2.trans hp.2.2.1⟩, hue⟩
  · obtain ⟨s₁, hs₁, k1, -⟩ := hLk.symm.cut (run_c c).continuousOn (hc.1.mono (Icc_subset_Icc_left hvI.1)) hγc.continuousOn (hγi.mono (Icc_subset_Icc_left t.2.1))
      (s := τ) ⟨hτ.1, hτ.2.le⟩
    refine ⟨s₁, ⟨hs₁.1, lt_of_le_of_ne hs₁.2 fun e => ?_⟩, k1.symm⟩
    have h7 := k1.top
    rw [e, hγ1, ← hc1] at h7
    exact hτ.2.ne (hc.1 ⟨hvI.1.trans hτ.1, hτ.2.le⟩ ⟨zero_le_one, le_rfl⟩ h7)

/-- From the start near the exit. -/
theorem cl_nic (hk : 0 < k) (hm : 0 ≤ m) (h1 : -2 < h) (h2 : h < 0) {U : TestFamily} {F : HField} (hc : N4_5I.Good c) (hC : Cln m c)
    (hp : p.ofChord c) (hs : p.side = .left) (hl : p.last < 1) {y₀ y₁ : ℝ} (he : c.run p.last = realPt y₁) (hy : y₁ < 0) (h01 : y₀ ≤ y₁) {ξ : ℝ}
    (hb : realPt ξ ∈ p.base) (hξ : ξ < -m) (hL : Lok k m h U ξ c F) {O V : Set Sph} (hV : V ⊆ O) (hN : Nic ξ V c (gr k m h ξ F)) :
    Cl k h m U c F O y₀ p.first p.last ξ := by
  obtain ⟨t, a1, a2, a3, a4⟩ := hN
  refine cl_of hk hm h1 h2 hc hC hp hs hl he hy h01 hb hξ hL a1 (fun h => a2 ?_) a3 fun r hr _ => hV (a4 r hr)
  rcases h with h | ⟨x, -, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨(x:ℂ), Complex.ofReal_im x, h⟩

/-- From a start on a small base. -/
theorem cl_hits (hk : 0 < k) (hm : 0 ≤ m) (h1 : -2 < h) (h2 : h < 0) {U : TestFamily} {F : HField} (hc : N4_5I.Good c) (hC : Cln m c)
    (hp : p.ofChord c) (hs : p.side = .left) (hl : p.last < 1) {y₀ y₁ : ℝ} (he : c.run p.last = realPt y₁) (hy : y₁ < 0) (h01 : y₀ ≤ y₁) {ξ : ℝ}
    (hb : realPt ξ ∈ p.base) (hξ : ξ < -m) (hL : Lok k m h U ξ c F) {O : Set Sph} (hO : closure (onSphere p.dom) ⊆ O) (hN : Hits ξ (flk .left 0) c (gr k m h ξ F)) :
    Cl k h m U c F O y₀ p.first p.last ξ := by
  obtain ⟨t, a1, a2, a3⟩ := hN
  exact cl_of hk hm h1 h2 hc hC hp hs hl he hy h01 hb hξ hL a1 a2 a3 fun r _ h => hO h

end IGBlueprint.Lib.N72_4Fin.Mg
