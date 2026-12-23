import IGBlueprint.Lib.N72_3FinRooPth
import IGBlueprint.Lib.N72_3FinRooMis
import IGBlueprint.Lib.N53_2FinWls
import IGBlueprint.Lib.N56_4FinRay

/-!
# Node 72.3: `RayStep`

`sf_of`: the data of one field give the lifted ray between the walls. `rayStep`: the plane ray of the counterflow source has this lift; the law passes from the field
to the ray.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_3Fin.Roo

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (upSet downSet)
open IGBlueprint.Lib.N48_4Fin (Str strip crd real_mem sgn meas_sgn)
open IGBlueprint.Lib.N55_1Fin
open IGBlueprint.Lib.N53_4Fin (Own)

variable {K ρ μ : ℝ} {p : Seed} {a c : Passage} {T : Set Lens} {d : InwardLift} {B : Lens → Curve} {X : Curve}

theorem dz (u : ℂ) : deck 0 u = u := by simp [deck]

theorem strip_neg (hd : d.valid) : (strip d.L).run 1 = pt (-1) := by
  obtain ⟨hb, ht⟩ := N56_1Fin.re_ends hd
  have hF : ContinuousOn (fun u => pt (N48_4Fin.stp d.L u)) (Icc 0 1) := OnePoint.continuous_coe.comp_continuousOn (N48_4Fin.stp_cont hd.2.2.2.1 hb ht)
  obtain ⟨ψ, hψ⟩ := N62_7Fin.exists_clocked hF
  have := hψ.run 1 ⟨zero_le_one, le_rfl⟩
  rw [hψ.one] at this
  exact this.trans (congrArg pt (N48_4Fin.stp_one _))

/-- At most one visit. -/
theorem vis_one (hd : d.valid) {u : ℂ} (h : Vs (strip d.L) u ≤ 1) {s t : ℝ} (hs : d.L s = u) (ht : d.L t = u) : s = t := by
  obtain ⟨A, hA, hAm, -, hAr⟩ := N56_4Fin.exists_time hd
  refine hA.injective (encard_le_one_iff.1 h _ _ ?_ ?_)
  · exact ⟨Ioo_subset_Icc_self (hAm s), by rw [hAr, hs]⟩
  · exact ⟨Ioo_subset_Icc_self (hAm t), by rw [hAr, ht]⟩

theorem vis_two (hd : d.valid) {u : ℂ} {s t : ℝ} (hst : s < t) (hs : d.L s = u) (ht : d.L t = u) : 2 ≤ Vs (strip d.L) u := by
  by_contra h
  exact hst.ne (vis_one hd (not_lt.1 fun h' => h (N55_1Fin.two_le_iff.1 h')) hs ht)

/-- No double visit of a wall point at a contact with a far sheet. -/
def Far (k : ℤ) (a c : Passage) (T : Set Lens) (B : Lens → Curve) : Prop := ∀ l ∈ T, ∀ x' : ℝ, x' ≠ 0 → ∀ z ∈ Qk k a c ∪ Ql k a c,
  l.chart (realPt x') = packed z → (B l).visits (realPt (-x'⁻¹)) ≤ 1

theorem far_one (L : Lz a c T B X) {k : ℤ} (hF : Far k a c T B) {z : ℂ} (hz : z ∈ Qk k a c ∪ Ql k a c) : Vs X z ≤ 1 := by
  have hw : z ∈ Wl a c := by
    rcases hz with h | h
    · exact .inr h.1
    · exact .inl h.2
  by_cases hc : z ∈ range a.pos ∩ range c.pos
  · exact (L.con _ hc).le
  obtain ⟨l, hl, x', hx, e⟩ := L.wall_bank hw hc
  rw [L.visits_lens hl (real_mem (-x'⁻¹)) (by rw [N53_5Fin.exch_real hx, e]) hc]
  exact hF l hl x' hx z hz e

/-- The neighbour sheets. -/
theorem two_near (S : Str a c) {u : ℂ} (h0 : u ∈ Bd a c) (h1 : deck 1 u ∈ Bd a c) : u ∈ range a.pos ∧ deck 1 u ∈ range c.pos := by
  have := two_sheets S u (n := 0) (by rw [dz]; exact h0.1) (by simpa using h1.2)
  rw [dz, zero_add] at this
  exact this

theorem between (S : Str a c) {u : ℂ} {i j k : ℤ} (hi : deck i u ∈ Bd a c) (hj : deck j u ∈ Bd a c) (h1 : i ≤ k) (h2 : k ≤ j) : deck k u ∈ Bd a c := by
  obtain ⟨n₀, n₁, h⟩ := exists_sheets S u
  rw [h, Finset.mem_Icc] at hi hj ⊢
  omega

/-- **The lifted ray between the walls, from the data of one field.** -/
theorem sf_of {e : Prop} (hd : d.valid) (hs : strip d.L = X) (V : Vw K a c X) (L : Lz a c T B X) (P : Ps a c T d)
    (h1 : ¬ e → Far 1 a c T B) (h2 : e → Far 2 a c T B) (hl : e → c.pos = deck 1 ∘ a.pos) (hg : (range c.pos ∩ range (deck 1 ∘ a.pos)).Nonempty) :
    Sf e a c T d := by
  subst hs
  have hBd : ∀ t, d.L t ∈ Bd a c := fun t => by
    obtain ⟨A, hA, hAm, -, hAr⟩ := N56_4Fin.exists_time hd
    by_contra hn
    have h3 := V.off _ hn
    unfold Vs Curve.visits at h3
    rw [encard_eq_zero] at h3
    exact eq_empty_iff_forall_notMem.1 h3 (A t) ⟨Ioo_subset_Icc_self (hAm t), hAr t⟩
  have S := L.str
  refine ⟨S, L.inc, L.all, L.one, hBd, fun u hu => ?_, fun u hu n s t e1 e2 => ?_, fun s t u h1 h2 e1 e2 hw => ?_, ?_, P.off, P.bka, P.bkc, P.seg,
    fun he => by rw [hl he], fun he u hu1 hu0 s t => ?_, hg⟩
  · obtain ⟨A, hA, hAm, hAs, hAr⟩ := N56_4Fin.exists_time hd
    have h3 := V.on u hu
    obtain ⟨q, hq, e⟩ : ((strip d.L).times (packed u)).Nonempty := by
      rw [nonempty_iff_ne_empty]; intro h
      unfold Vs Curve.visits at h3
      rw [h, encard_empty] at h3; exact absurd h3 (by norm_num)
    have hne : ∀ z : ℂ, z ∉ N29_5Fin.Diam → packed u ≠ pt z := fun z hz h => hz (OnePoint.coe_injective h ▸ N29_5Fin.pk_mem u)
    have hq' : q ∈ Ioo (0:ℝ) 1 := by
      refine ⟨lt_of_le_of_ne hq.1 fun h => ?_, lt_of_le_of_ne hq.2 fun h => ?_⟩
      · rw [← h, strip_one hd] at e; exact hne 1 N29_5Fin.one_notMem_Diam e.symm
      · rw [h, strip_neg hd] at e; exact hne (-1) N29_5Fin.neg_one_notMem_Diam e.symm
    obtain ⟨t, rfl⟩ := hAs q hq'
    exact ⟨t, packed_inj (by rw [← hAr, e])⟩
  · -- a contact in any sheet
    have hu0 : deck 0 u ∈ Bd a c := by
      rw [dz]
      obtain ⟨⟨x, hx⟩, y, hy⟩ := hu
      exact ⟨hx ▸ (N29_5Fin.range_notMem_sides S.la x).2, hy ▸ (N29_5Fin.range_notMem_sides S.lc y).1⟩
    have hun : deck n u ∈ Bd a c := e1 ▸ hBd s
    refine vis_one hd ?_ e1 e2
    rcases lt_trichotomy n 0 with hn | hn | hn
    · by_cases he : e
      · refine far_one L (h2 he) (.inr ?_)
        have h3 := two_sheets S u (n := n) hun.1 (between S hun hu0 (by omega) (by omega)).2
        have h4 : deck (n + 2) u ∈ range c.pos := by
          rcases (show n = -1 ∨ n + 1 ≤ -1 by omega) with h | h
          · obtain ⟨x, hx⟩ := hu.1
            rw [hl he, h]; exact ⟨x, by rw [← hx]; rfl⟩
          · have h5 := two_sheets S u (n := n + 1) (between S hun hu0 (by omega) (by omega)).1 (between S hun hu0 (by omega) (by omega)).2
            rw [show n + 1 + 1 = n + 2 by ring] at h5; exact h5.2
        obtain ⟨y, hy⟩ := h4
        exact ⟨⟨y, by show deck (-2) (c.pos y) = _; rw [hy, deck_deck]; congr 1; ring⟩, h3.1⟩
      · refine far_one L (h1 he) (.inr ?_)
        have h3 := two_sheets S u (n := n) hun.1 (between S hun hu0 (by omega) (by omega)).2
        obtain ⟨y, hy⟩ := h3.2
        exact ⟨⟨y, by show deck (-1) (c.pos y) = _; rw [hy, deck_deck]; congr 1; ring⟩, h3.1⟩
    · subst hn
      rw [dz]; exact V.touch u hu
    · have h3 := two_sheets S u (n := n - 1) (between S hu0 hun (by omega) (by omega)).1 (by rw [sub_add_cancel]; exact hun.2)
      rw [sub_add_cancel] at h3
      by_cases he : e
      · refine far_one L (h2 he) (.inl ⟨h3.2, ?_⟩)
        have h4 : deck (n - 2) u ∈ range a.pos := by
          rcases (show n = 1 ∨ 0 ≤ n - 2 by omega) with h | h
          · obtain ⟨y, hy⟩ := hu.2
            rw [hl he] at hy
            refine ⟨y, ?_⟩
            rw [← hy, h, Function.comp_apply, deck_deck]; simp [deck]
          · have h5 := two_sheets S u (n := n - 2) (between S hu0 hun (by omega) (by omega)).1 (between S hu0 hun (by omega) (by omega)).2
            exact h5.1
        obtain ⟨y, hy⟩ := h4
        exact ⟨y, by show deck 2 (a.pos y) = _; rw [hy, deck_deck]; congr 1; ring⟩
      · refine far_one L (h1 he) (.inl ⟨h3.2, ?_⟩)
        obtain ⟨y, hy⟩ := h3.1
        exact ⟨y, by show deck 1 (a.pos y) = _; rw [hy, deck_deck]; congr 1; ring⟩
  · obtain ⟨A, hA, hAm, -, hAr⟩ := N56_4Fin.exists_time hd
    have h3 := V.two _ hw
    have h4 : ({A s, A t, A u} : Set ℝ) ⊆ (strip d.L).times (packed (d.L t)) := by
      rintro _ (rfl | rfl | rfl)
      · exact ⟨Ioo_subset_Icc_self (hAm s), by rw [hAr, e1]⟩
      · exact ⟨Ioo_subset_Icc_self (hAm t), by rw [hAr]⟩
      · exact ⟨Ioo_subset_Icc_self (hAm u), by rw [hAr, e2]⟩
    have h5 := (encard_le_encard h4).trans h3
    rw [encard_insert_of_notMem (by
      rintro (h | h)
      · exact (hA h1).ne h
      · exact (hA (h1.trans h2)).ne h), encard_pair (hA h2).ne] at h5
    exact absurd h5 (by norm_num)
  · refine V.cnt.mono ?_
    rintro u ⟨hu, s, t, hst, e1, e2⟩
    exact ⟨hu, vis_two hd hst e1 e2⟩
  · obtain ⟨⟨x, hx⟩, y, hy⟩ := two_near S hu0 hu1
    refine ⟨fun e1 e2 => vis_one hd (far_one L (h1 he) (.inr ⟨⟨y, ?_⟩, x, hx⟩)) e1 e2, fun e1 e2 => vis_one hd (far_one L (h1 he) (.inl ⟨⟨y, hy⟩, x, ?_⟩)) e1 e2⟩
    · show deck (-1) (c.pos y) = _; rw [hy, deck_deck]; simp [deck]
    · show deck 1 (a.pos x) = _; rw [hx]

/-- **The chords leave their past at once.** -/
theorem own_ae (hp : p.sector K) : ∀ᵐ x ∂wpField p.r, ∀ l : Lens, l.occupied p (sectorWalls p x.rep) → l.scaled → Own (crd K p x.rep l) := by
  have hq : ∀ᵐ f ∂(gapHeights p.q).law, Own (graphPath K (criticalPair K) (sgn K f)) := by
    have h1 : ∀ᵐ g ∂(criticalPair K).field K, Own (graphPath K (criticalPair K) g) :=
      (N50_2Fin.stg_ae hp.1).mono fun g hg => N53_4Fin.own_of hg.good hg.path
    rw [show p.q = dual K from hp.2.1]
    rw [← N53_5Fin.law_big hp.1] at h1
    exact ae_of_ae_map (meas_sgn K).aemeasurable h1
  filter_upwards [N53_5Fin.two_ae hp, N48_6Fin.shf_ae hp, N42_4Fin.lawStep K p _ hp hq] with x ⟨a1, _⟩ a2 a5 l h1 h2
  obtain ⟨m, hm⟩ := N40_4Fin.sector_shift p x
  obtain ⟨b1, b2⟩ := a2 m
  have hw : N40_4Fin.walls p x = sectorWalls p (shift x.rep (m * p.r)) := by rw [← hm]; rfl
  rw [hw, hm] at a5
  rw [← N48_6Fin.crd_shf a1.shape h1 m x.rep]
  exact a5 _ (N48_4Fin.occ_shf a1.shape b1 b2 h1) ((N36_2Fin.scaled_dl (j := m)).2 h2)

/-- The lenses, their chords and the path. -/
theorem lens_path (hp : p.sector K) {g : PlaneField} (G : Sec K p g) (hO : ∀ l : Lens, l.occupied p (sectorWalls p g) → l.scaled → Own (crd K p g l))
    (hd : d.valid) (hs : strip d.L = conicalPath K p g) :
    ∃ T, (∀ l ∈ T, l.occupied p (sectorWalls p g) ∧ l.scaled) ∧ Lz (wa p g) (wc p g) T (crd K p g) (conicalPath K p g) ∧ Ps (wa p g) (wc p g) T d := by
  rcases lt_or_ge K 8 with h | h
  · have hK : narrow K := ⟨hp.1, h⟩
    obtain ⟨T, φ, S, hT, R, hS⟩ := low_path hK G
    have h0 : conicalPath K p g = strip S := by
      have := hS 0
      rw [shift_zero] at this
      rw [this]; exact congrArg strip (show (fun s => deck 0 (S s)) = S from funext fun s => dz _)
    have H : N48_6Fin.Sct K p g := ⟨G.two.shape, G.two.str, G.shf, G.two.chd⟩
    have hco : concatenates K p g (conicalPath K p g) := by
      obtain ⟨h1, h2⟩ := (N48_6Fin.stg_of H hT R).low 0
      rw [shift_zero] at h1 h2
      rw [show conicalPath K p g = lowStrip K p g from ite_eq_left hK.2]
      exact Classical.epsilon_spec (p := concatenates K p g) ⟨_, h1⟩
    obtain ⟨-, ⟨-, -, -, -, -, -, -, -, b1, b2, -⟩, -⟩ := hco
    exact ⟨T, hT, h0 ▸ run_lz R fun l hl => (hT l hl).1, ps_low hd R (fun l hl => hO l (hT l hl).1 (hT l hl).2) (hs.trans h0) (hs ▸ b1) (hs ▸ b2)⟩
  · have hG := G.two.shape.2.2.2.2.2.1 h
    obtain ⟨k, -, -⟩ := hi_lz (high_hi h G.two) (fun l' h' =>
      (N46_3Fin.dom_full hG.2 G.two.lens.1.1).trans (N46_3Fin.dom_full hG.2 h').symm) (by have := G.two.trace h; exact this)
    refine ⟨{occupiedStrip p (sectorWalls p g)}, by rintro _ rfl; exact G.two.lens, ?_,
      ps_high hd (high_hi h G.two) (hO _ G.two.lens.1 G.two.lens.2) (hs.trans (high_path h g))⟩
    rw [high_path h]
    exact ⟨k.str, k.inc, k.all, k.one, k.ne, by rintro _ rfl; exact k.ch _ rfl, k.pnt, k.bnd, k.con, by rintro _ rfl; exact k.len _ rfl, k.oth⟩

/-- The contacts of the walls go to the end where the inward path closes. -/
theorem far_ends (S : Str a c) (h : ∀ b : ℝ, ∃ z ∈ range a.pos ∩ range c.pos, z.re < b) (x : ℝ) : ∃ y < x, a.pos y ∈ range c.pos := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (S.la.hi.eventually (eventually_gt_atTop 0))
  obtain ⟨m, hm⟩ := (isCompact_Icc (a := x) (b := max x N)).bddBelow_image (Complex.continuous_re.comp S.la.cont).continuousOn
  obtain ⟨z, ⟨⟨y, rfl⟩, hz⟩, h1⟩ := h (min m 0)
  refine ⟨y, not_le.1 fun hxy => ?_, hz⟩
  rcases le_total y (max x N) with h2 | h2
  · exact absurd (hm ⟨y, ⟨hxy, h2⟩, rfl⟩) (not_le.2 (h1.trans_le (min_le_left _ _)))
  · exact absurd (hN y ((le_max_right _ _).trans h2)) (not_lt.2 (h1.trans_le (min_le_right _ _)).le)

/-- What the field gives of one ray. -/
def Rf (K ρ : ℝ) (e : PlaneRay) : Prop := ∃ (a c : Passage) (T : Set Lens) (j : ℤ), Sf (ρ = crit K) a c T (e.logInward j) ∧
  (K < 8 → ∀ x : ℝ, ∃ y < x, a.pos y ∈ range c.pos) ∧ N56_4Fin.Dr (e.logInward j) (fun s => -e.U s + j*fullTurn) ∧
  (e.logInward j).separator (fun s => -e.U s + j*fullTurn) (fun s => -e.V s + j*fullTurn)

/-- **Step 1.** -/
theorem rayStep : RayStep := by
  intro hS K ρ μ hK hr hav
  have hl := N55_1Fin.lam_pos hK
  have hK0 : 0 < K := by linarith
  have hρ : 0 < ρ + 2 := by unfold crit at hr; linarith
  set p := counterSource K ρ μ with hpd
  have hq : p.q = dual K := rfl
  have hpr : p.r = (ρ + 2) * lam K := par_r hK
  have hld : 0 < lam (dual K) := div_pos Real.pi_pos (Real.sqrt_pos.2 (dual_pos hK))
  have hhalf : period p.q / 2 = (crit K + 2) * lam K := by rw [hq, period_dual hK]; unfold crit; ring
  have hp : p.sector K := by
    refine ⟨hK, rfl, ⟨dual_pos hK, ?_⟩, ?_⟩
    · show -2 < (ρ + 2) * lam K / lam (dual K) - 2
      have := div_pos (mul_pos hρ hl) hld
      linarith
    · rw [hhalf, hpr]; exact mul_le_mul_of_nonneg_right (by linarith) hl.le
  have hr0 : 0 < p.r := by rw [hpr]; positivity
  have hin : inwardGraph K p (conicalPath K p) := by
    rcases lt_or_ge K 8 with h | h
    · rw [N56_4Fin.conical_low ⟨hK, h⟩]; exact hS.2 K p ⟨hK, h⟩ hp
    · rw [show conicalPath K p = highStrip K p from funext fun g => ite_eq_right (not_lt.2 h)]; exact hS.1 K p h hp
  obtain ⟨hX, hXl⟩ := N56_4Fin.ray_law hin
  obtain ⟨hqg, -, -, -, -, -, -, -, hae, -⟩ := hin
  have m1 : ∀ᵐ x ∂wpField p.r, ρ ≠ crit K → ∀ l : Lens, l.occupied p (sectorWalls p x.rep) → l.scaled → ∀ x' : ℝ, x' ≠ 0 →
      ∀ z ∈ Qk 1 (wa p x.rep) (wc p x.rep) ∪ Ql 1 (wa p x.rep) (wc p x.rep), l.chart (realPt x') = packed z → (crd K p x.rep l).visits (realPt (-x'⁻¹)) ≤ 1 := by
    by_cases he : ρ = crit K
    · exact ae_of_all _ fun x h => absurd he h
    · have h1 : period p.q / 2 < ((1:ℤ):ℝ) * p.r := by
        rw [hhalf, hpr, Int.cast_one, one_mul]
        exact mul_lt_mul_of_pos_right (by linarith [lt_of_le_of_ne hr (Ne.symm he)]) hl
      exact (missk_rep hp h1).mono fun x h _ => h
  have m2 := missk_rep (k := 2) hp (by
    rw [hhalf, hpr]; push_cast
    nlinarith [mul_pos hρ hl, mul_le_mul_of_nonneg_right (show crit K + 2 ≤ ρ + 2 by linarith) hl.le])
  have key : ∀ᵐ x ∂wpField p.r, Rf K ρ (planeVersion (p.exteriorSeed K) (exteriorCoordinate p K x)) := by
    filter_upwards [sec_ae hp, N55_1Fin.viewStep K p hp, own_ae hp, m1, m2, N53_2Fin.base_ae hp, hae]
      with x G ⟨V, _⟩ hO b1 b2 hC ⟨⟨j, c1, c2, c3, c4, c5⟩, _⟩
    set e := planeVersion (p.exteriorSeed K) (exteriorCoordinate p K x)
    have hs : strip (e.logInward j).L = conicalPath K p x.rep := (N48_4Fin.packed_strip e j).symm.trans c1
    obtain ⟨T, hT, L, P⟩ := lens_path hp G hO c2 hs
    have hsame : ρ = crit K → (wc p x.rep).pos = deck 1 ∘ (wa p x.rep).pos := fun h => hC.same (by rw [hhalf, hpr, h])
    refine ⟨_, _, T, j, sf_of c2 hs V L P (fun h l hl => b1 h l (hT l hl).1 (hT l hl).2) (fun _ l hl => b2 l (hT l hl).1 (hT l hl).2) hsame ?_, fun h8 => ?_,
      ⟨c2, c3, c4⟩, c5⟩
    · have h1 : p.r < 2 * lam p.q := by
        rw [hpr, hq, show lam (dual K) = K / 4 * lam K by
          rw [lam_dual hK]; field_simp]
        unfold avoid at hav; nlinarith
      obtain ⟨s, -, t, -, h2⟩ := hC.far h1 0
      exact ⟨_, ⟨s, rfl⟩, t, h2.symm⟩
    · exact far_ends G.two.str (G.two.shape.2.2.2.2.2.2 h8).1.1
  have := N42_4Fin.prob_wp hp
  have h3 := N27_3Fin.ae_map_std' (N40_4Fin.stdAe_wp hr0) hX (hXl ▸ N22_1Local.stdAe_rayLaw hqg) key
  rw [hXl] at h3
  have hs : 0 < Real.sqrt K := Real.sqrt_pos.2 hK0
  have e3 : (p.exteriorSeed K).rayLaw = wpLaw K ρ μ := by
    show wpLaw K (p.r / lam K - 2) (-p.b / Real.sqrt K) = _
    congr 1
    · rw [hpr, mul_div_cancel_right₀ _ hl.ne']; ring
    · show -(-μ * Real.sqrt K) / Real.sqrt K = μ
      rw [neg_mul, neg_neg, mul_div_cancel_right₀ _ hs.ne']
  rw [e3] at h3
  exact h3

end IGBlueprint.Lib.N72_3Fin.Roo
