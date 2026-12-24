import IGBlueprint.Lib.N11_4RrdBnk

/-!
# Node 11.4, `RearStep`: a bank whose flank ends in the block

As `N11_4RrdBnk`, with two changes: the flank `F` ends in the set `P` of all that comes before (not at the other end), and the values before
the flank lie in a smaller set `Q`, of which alone the levels are known.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex

namespace IGBlueprint.Lib.N11_4Rdp

open IGBlueprint.R11w.Rrd
open IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4F IGBlueprint.R11w.Rom
open IGBlueprint.Lib.N11_4FrC (line_cl)

local notation "I" => unitInterval

/-- **The order along a bank.** -/
theorem afterP {e : End} {Φ : SphereMap} {V : Region} (hΦ : Extended Φ half V) (hVh : V ⊆ half) (hg : Φ pole = e.turn (pt 0))
    {F : ℝ → Sph} (hF : ContinuousOn F I) (hFi : InjOn F I) (hFh : ∀ u ∈ I, F u ∈ closure half) (F0 : F 0 = e.turn (pt 0))
    (hFV : ∀ u ∈ I, F u ∉ V) {P : Set Sph} (F1 : F 1 ∈ P) (Fp : e.turn pole ∈ P) (hP : Rooted P) (hPV : Disjoint P V)
    (htip : Φ (pt 0) ∈ P) (s : Side) {x x' : ℝ} (h0 : 0 < x) (h1 : x < x') {c : ℝ} (hc : 0 < c)
    (hc1 : c < 1) (hoff : ∀ u ∈ Icc 0 c, F u ∉ P) (hx : Φ (realPt (s.sign * x)) = F c) :
    Φ (realPt (s.sign * x')) ∉ P ∪ F '' Ioc c 1 := by
  intro hx'
  obtain ⟨K, hKP, hK, htK, p, hpK, hp⟩ := hP _ htip
  obtain ⟨K₂, hK₂P, hK₂, h1K₂, p₂, hpK₂, hp₂⟩ := hP _ F1
  have hsub : Icc 0 c ⊆ I := Icc_subset_Icc_right hc1.le
  -- a connected set which joins the point over `x'` to a point off the half plane
  obtain ⟨M, hM, hxM, ⟨q, hqM, hq⟩, hMV, hMF⟩ : ∃ M : Set Sph, IsPreconnected M ∧ Φ (realPt (s.sign * x')) ∈ M ∧ (∃ q ∈ M, q ∉ half) ∧
      Disjoint M V ∧ ∀ u ∈ Icc 0 c, F u ∉ M := by
    rcases hx' with h | ⟨c', hc', h⟩
    · obtain ⟨K', h1, h2, h3, h4⟩ := hP _ h
      exact ⟨K', h2, h3, h4, hPV.mono_left h1, fun u hu k => hoff u hu (h1 k)⟩
    · have hsub' : Icc c' 1 ⊆ I := Icc_subset_Icc_left (hc.le.trans hc'.1.le)
      refine ⟨F '' Icc c' 1 ∪ K₂, (isPreconnected_Icc.image _ (hF.mono hsub')).union (F 1) ⟨1, ⟨hc'.2, le_rfl⟩, rfl⟩ h1K₂ hK₂,
        Or.inl ⟨c', ⟨le_rfl, hc'.2⟩, h⟩, ⟨p₂, Or.inr hpK₂, hp₂⟩,
        disjoint_left.2 ?_, ?_⟩
      · rintro _ (⟨u, hu, rfl⟩ | hu) h2
        · exact hFV u (hsub' hu) h2
        · exact disjoint_left.1 hPV (hK₂P hu) h2
      · rintro u hu (⟨v, hv, h2⟩ | h2)
        swap
        · exact hoff u hu (hK₂P h2)
        have := hFi (hsub' hv) (hsub hu) h2
        linarith [hu.2, hv.1, hc'.1]
  have hA : IsPreconnected (below ∪ {p, q}) := below_conn.subset_closure subset_union_left
    (union_subset subset_closure (by rintro w (rfl | rfl); exacts [compl_below hp, compl_below hq]))
  have hN : IsPreconnected ((below ∪ {p, q}) ∪ K ∪ M) :=
    IsPreconnected.union q (Or.inl (Or.inr (Or.inr rfl))) hqM (IsPreconnected.union p (Or.inr (Or.inl rfl)) hpK hA hK) hM
  refine cross hΦ hVh hg s h0 h1 hc (hF.mono hsub) (hFi.mono hsub) F0 (fun u hu h => ?_) (fun u hu => hFV u (hsub hu)) hx hN ?_
    (fun u hu h => ?_) (Or.inl (Or.inr htK)) (Or.inr hxM)
  · exact hoff u hu (h ▸ Fp)
  · refine disjoint_left.2 ?_
    rintro w (((h | rfl | rfl) | h) | h) hw
    · exact disjoint_left.1 below_half h (subset_closure (hVh hw))
    · exact hp (hVh hw)
    · exact hq (hVh hw)
    · exact disjoint_left.1 hPV (hKP h) hw
    · exact disjoint_left.1 hMV h hw
  · rcases h with ((h | h | h) | h) | h
    · exact disjoint_left.1 below_half h (hFh u (hsub hu))
    · exact hoff u hu (h ▸ hKP hpK)
    · exact hMF u hu ((show F u = q from h) ▸ hqM)
    · exact hoff u hu (hKP h)
    · exact hMF u hu h

/-- One side of the line, its flank `F` from the end, and the path so far. -/
structure BankP (e : End) (d : ChordData) (P : Set Sph) (s : Side) (F : ℝ → Sph) : Prop where
  good : d.good
  goal : d.f pole = e.turn (pt 0)
  cont : ContinuousOn F I
  inj : InjOn F I
  half : ∀ u ∈ I, F u ∈ closure half
  start : F 0 = e.turn (pt 0)
  fin : F 1 ∈ P
  pole : e.turn pole ∈ P
  off : ∀ u ∈ I, F u ∉ d.region
  root : Rooted P
  closed : IsClosed P
  past : Disjoint P d.region
  tip : d.f (pt 0) ∈ P
  bank : ∀ x, 0 < x → d.f (realPt (s.sign * x)) ∈ F '' I ∪ P

variable {e : End} {d : ChordData} {P : Set Sph} {s : Side} {F : ℝ → Sph}

theorem BankP.ofs (B : BankP e d P s F) {x : ℝ} (h0 : 0 < x) {c : ℝ} (hn : d.f (realPt (s.sign * x)) ∉ F '' Icc 0 c) :
    d.f (realPt (s.sign * x)) ∈ P ∪ F '' Ioc c 1 := by
  rcases B.bank x h0 with ⟨u, hu, h⟩ | h
  · refine Or.inr ⟨u, ⟨not_le.1 fun k => hn ⟨u, ⟨hu.1, k⟩, h⟩, hu.2⟩, h⟩
  · exact Or.inl h

section
variable (B : BankP e d P s F) {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (hoff : ∀ u ∈ Icc 0 c, F u ∉ P)
include B hc hoff

/-- The far part of the bank is closed and does not hold the end. -/
theorem far_closedP : IsClosed (P ∪ F '' Icc c 1) ∧ e.turn (pt 0) ∉ P ∪ F '' Icc c 1 := by
  refine ⟨B.closed.union (isCompact_Icc.image_of_continuousOn (B.cont.mono (Icc_subset_Icc_left hc.le))).isClosed, ?_⟩
  rintro (h | ⟨u, hu, h⟩)
  · exact hoff 0 ⟨le_rfl, hc.le⟩ (B.start ▸ h)
  · have := B.inj ⟨hc.le.trans hu.1, hu.2⟩ ⟨le_rfl, zero_le_one⟩ (h.trans B.start.symm)
    linarith [hu.1]

include hc1

/-- Once on the near part of the flank, the bank staysP there. -/
theorem staysP {x x' : ℝ} (h0 : 0 < x) (h1 : x < x') (hx : d.f (realPt (s.sign * x)) ∈ F '' Icc 0 c) :
    d.f (realPt (s.sign * x')) ∈ F '' Icc 0 c := by
  by_contra hn
  have hx' := B.ofs (h0.trans h1) hn
  have key : ∀ y, 0 < y → y < x' → ∀ u ∈ Ioc 0 c, d.f (realPt (s.sign * y)) = F u → False := fun y hy hyx u hu h =>
    afterP B.good.2.1 B.good.2.2 B.goal B.cont B.inj B.half B.start B.off B.fin B.pole B.root B.past B.tip s hy hyx hu.1
      (hu.2.trans_lt hc1) (fun v hv => hoff v ⟨hv.1, hv.2.trans hu.2⟩) h
      (hx'.imp_right fun ⟨v, hv, e⟩ => ⟨v, ⟨hu.2.trans_lt hv.1, hv.2⟩, e⟩)
  obtain ⟨u, hu, hxu⟩ := hx
  rcases hu.1.eq_or_lt with h | h
  swap
  · exact key x h0 h1 u ⟨h, hu.2⟩ hxu.symm
  -- the bank is at the end: a little before it is close to it
  obtain ⟨hcl, hE⟩ := far_closedP B hc hoff
  have hxE : d.f (realPt (s.sign * x)) = e.turn (pt 0) := by rw [← hxu, ← h, B.start]
  have hop : IsOpen ((fun x : ℝ => d.f (realPt (s.sign * x))) ⁻¹' (P ∪ F '' Icc c 1)ᶜ) :=
    hcl.isOpen_compl.preimage (line_cts B.good s)
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hop x (by show d.f (realPt (s.sign * x)) ∉ _; rw [hxE]; exact hE)
  set y₀ := max (x / 2) (x - ε / 2) with hy₀
  have hy1 : y₀ < x := max_lt (by linarith) (by linarith)
  have hy2 : 0 < y₀ := (half_pos h0).trans_le (le_max_left _ _)
  have hin : ∀ y ∈ Icc y₀ x, d.f (realPt (s.sign * y)) = e.turn (pt 0) := fun y hy => by
    by_contra hne
    have hyb : y ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hy.1, hy.2, le_max_right (x / 2) (x - ε / 2)]
    have hyn : d.f (realPt (s.sign * y)) ∉ P ∪ F '' Icc c 1 := hb hyb
    rcases B.bank y (hy2.trans_le hy.1) with ⟨v, hv, h2⟩ | h2
    · rcases hv.1.eq_or_lt with h3 | h3
      · exact hne (by rw [← h2, ← h3, B.start])
      · refine key y (hy2.trans_le hy.1) (hy.2.trans_lt h1) v ⟨h3, le_of_not_ge fun h4 => hyn (Or.inr ⟨v, ⟨h4, hv.2⟩, h2⟩)⟩ h2.symm
    · exact hyn (Or.inl h2)
  have hσ : s.sign ≠ 0 := by cases s <;> simp [Side.sign]
  have h2 := N11_4Rga.fib_fin B.good (C := (fun y : ℝ => ((s.sign * y : ℝ) : ℂ)) '' Icc y₀ x)
    (isPreconnected_Icc.image _ (by fun_prop)) (by rintro _ ⟨y, -, rfl⟩; show 0 ≤ ((s.sign * y : ℝ) : ℂ).im; rw [ofReal_im])
    (y := e.turn (pt 0)) (by rintro _ ⟨y, hy, rfl⟩; exact hin y hy)
  have h3 := h2 ⟨y₀, ⟨le_rfl, hy1.le⟩, rfl⟩ ⟨x, ⟨hy1.le, le_rfl⟩, rfl⟩
  exact hy1.ne (mul_left_cancel₀ hσ (Complex.ofReal_injective h3))

/-- **The parameter at which the bank reaches the near part of its flank.** -/
theorem hitP : ∃ y, 0 < y ∧ (∀ x, 0 < x → x < y → d.f (realPt (s.sign * x)) ∈ P ∪ F '' Ioc c 1) ∧
    ∀ x, y < x → d.f (realPt (s.sign * x)) ∈ F '' Icc 0 c := by
  obtain ⟨hcl, hE⟩ := far_closedP B hc hoff
  set A : Set ℝ := {x | 0 < x ∧ d.f (realPt (s.sign * x)) ∈ F '' Icc 0 c} with hA
  have hbd : BddBelow A := ⟨0, fun x hx => hx.1.le⟩
  have hne : A.Nonempty := by
    have h1 := (line_lim B.good s).eventually (hcl.isOpen_compl.mem_nhds (B.goal ▸ hE : d.f pole ∈ (P ∪ F '' Icc c 1)ᶜ))
    obtain ⟨x, hx, h0⟩ := (h1.and (eventually_gt_atTop 0)).exists
    refine ⟨x, h0, ?_⟩
    by_contra hn
    exact hx ((B.ofs h0 hn).imp_right fun ⟨v, hv, h⟩ => ⟨v, ⟨hv.1.le, hv.2⟩, h⟩)
  have hN : IsClosed (F '' Icc 0 c) :=
    (isCompact_Icc.image_of_continuousOn (B.cont.mono (Icc_subset_Icc_right hc1.le))).isClosed
  have h0 : (0 : ℝ) ∈ (fun x : ℝ => d.f (realPt (s.sign * x))) ⁻¹' (F '' Icc 0 c)ᶜ := by
    show d.f (realPt (s.sign * 0)) ∉ _
    rw [mul_zero, N7_3Fin.realPt_zero]
    rintro ⟨u, hu, h⟩
    exact hoff u hu (h ▸ B.tip)
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (hN.isOpen_compl.preimage (line_cts B.good s)) 0 h0
  refine ⟨sInf A, hε.trans_le (le_csInf hne fun x hx => not_lt.1 fun h => ?_), fun x hx hlt => ?_, fun x hx => ?_⟩
  · refine hb (?_ : x ∈ Metric.ball (0 : ℝ) ε) hx.2
    rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx.1]
  · exact B.ofs hx fun h => notMem_of_lt_csInf hlt hbd ⟨hx, h⟩
  · obtain ⟨a, ha, hax⟩ := exists_lt_of_csInf_lt hne hx
    exact staysP B hc hc1 hoff ha.1 hax ha.2

end

/-- **The readings from two shores.** -/
theorem reads_of_shoresP {L n : ℝ} (hL : 0 < L) {Hi Lo : Side → Set Sph} {P Q : Side → Set Sph} {G : Side → ℝ → Sph} {c₁ c₂ : Side → ℝ} {r : Side → ℝ}
    (B : ∀ s, BankP e d (P s) s (G s)) (S : ∀ s, Shore e L n ∅ (G s) (Hi s) (Lo s) (c₁ s) (c₂ s))
    (hoff : ∀ s, ∀ u ∈ Icc 0 (c₁ s), G s u ∉ P s) (hQ : ∀ s, ∀ p ∈ Q s, p ∈ Lo s ∧ p ∉ e.near ((n + 11 / 8) * L))
    (tipQ : ∀ s, d.f (pt 0) ∈ Q s) (val : ∀ s x, 0 < x → d.f (realPt (s.sign * x)) ∈ G s '' I ∪ Q s)
    (hr : ∀ s x, 0 < x → d.f (realPt (s.sign * x)) ∈ e.near ((n + 5 / 8) * L) → d.f (realPt (s.sign * x)) ∉ P s → d.w.cum s x = r s) :
    ∃ y z : Side → ℝ, Reads e L n Hi Lo d r y z := by
  choose y y0 y1 y2 using fun s => hitP (B s) ((S s).pos.trans_le (S s).le) (S s).lt (hoff s)
  choose z z0 z1 z2 using fun s => hitP (B s) (S s).pos ((S s).le.trans_lt (S s).lt)
    fun u hu => hoff s u ⟨hu.1, hu.2.trans (S s).le⟩
  have hoff1 : ∀ s x, 0 < x → d.f (realPt (s.sign * x)) ∈ P s ∪ G s '' Ioc (c₁ s) 1 → ∀ v ∈ Icc 0 (c₁ s),
      G s v ≠ d.f (realPt (s.sign * x)) := by
    rintro s x - (h | ⟨w, hw, h⟩) v hv h'
    · exact hoff s v hv (h' ▸ h)
    · have := (B s).inj ⟨((S s).pos.trans_le (S s).le).le.trans hw.1.le, hw.2⟩ ⟨hv.1, hv.2.trans (S s).lt.le⟩ (h.trans h'.symm)
      linarith [hw.1, hv.2]
  have hoff2 : ∀ s x, 0 < x → d.f (realPt (s.sign * x)) ∈ P s ∪ G s '' Ioc (c₂ s) 1 → ∀ v ∈ Icc 0 (c₂ s),
      G s v ≠ d.f (realPt (s.sign * x)) := by
    rintro s x - (h | ⟨w, hw, h⟩) v hv h'
    · exact hoff s v ⟨hv.1, hv.2.trans (S s).le⟩ (h' ▸ h)
    · have := (B s).inj ⟨(S s).pos.le.trans hw.1.le, hw.2⟩ ⟨hv.1, hv.2.trans ((S s).le.trans (S s).lt.le)⟩ (h.trans h'.symm)
      linarith [hw.1, hv.2]
  have e0 : ∀ s : Side, d.f (realPt (s.sign * 0)) = d.f (pt 0) := fun s => by rw [mul_zero, N7_3Fin.realPt_zero]
  refine ⟨y, z, ⟨fun s => ⟨y0 s, ?_⟩, fun s x hx hxz => ?_, fun s x hx => ?_, fun s x hx hxy => ?_, fun s x hx => ?_, fun s x hx => ?_⟩⟩
  · by_contra h
    obtain ⟨x, h1, h2⟩ := exists_between (not_le.1 h)
    obtain ⟨u, hu, hu'⟩ := z2 s x h1
    have huc : u ∈ Icc 0 (c₁ s) := ⟨hu.1, hu.2.trans (S s).le⟩
    rcases y1 s x ((z0 s).trans h1) h2 with h3 | ⟨v, hv, h3⟩
    · exact hoff s u huc (hu' ▸ h3)
    · have := (B s).inj ⟨((S s).pos.trans_le (S s).le).le.trans hv.1.le, hv.2⟩ ⟨hu.1, huc.2.trans (S s).lt.le⟩ (h3.trans hu'.symm)
      linarith [hv.1, huc.2]
  · have hP : ∀ p ∈ Q s, high (-((n + 3 / 2) * L)) (e.turn p) := fun p hp => high_of (by nlinarith) (hQ s p hp).2
    rcases hx.eq_or_lt with h | h
    · rw [← h, e0]; exact hP _ (tipQ s)
    · rcases val s x h with ⟨v, hv, h3⟩ | h3
      · by_cases hvc : v ≤ c₂ s
        · exact (hoff2 s x h (z1 s x h hxz) v ⟨hv.1, hvc⟩ h3).elim
        · rw [← h3]; exact high_of (by nlinarith) ((S s).below v ⟨not_le.1 hvc, hv.2⟩)
      · exact hP _ h3
  · obtain ⟨u, hu, h⟩ := y2 s x hx
    rw [← h]; exact (S s).near u hu
  · rcases hx.eq_or_lt with h | h
    · rw [← h, e0]; exact (hQ s _ (tipQ s)).1
    · rcases val s x h with ⟨v, hv, h3⟩ | h3
      · by_cases hvc : v ≤ c₁ s
        · exact (hoff1 s x h (y1 s x h hxy) v ⟨hv.1, hvc⟩ h3).elim
        · rw [← h3]; exact (S s).low v ⟨not_le.1 hvc, hv.2⟩
      · exact (hQ s _ h3).1
  · obtain ⟨u, hu, h⟩ := z2 s x hx
    rw [← h]; exact (S s).high u hu
  · obtain ⟨u, hu, h⟩ := y2 s x hx
    refine hr s x ((y0 s).trans hx) ?_ ?_
    · rw [← h]; exact (S s).near u hu
    · rw [← h]; exact hoff s u hu

end IGBlueprint.Lib.N11_4Rdp
