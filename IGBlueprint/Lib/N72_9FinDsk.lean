import IGBlueprint.Lib.N72_9FinBan
import IGBlueprint.Lib.N5_2FinN
import IGBlueprint.Lib.N4_5B

/-!
# Node 72.9: a disk between the banks with a point far to the left

`no_disk`: the disk `C` cannot have a point far to the left on the side `D` of the bank `o`, if the far points of the other bank `s` are not on
this side: then an arc of `s` would be in both banks.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N72_9Fin.Cut
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)

variable {Z : BankPair} {C : Chamber} {M M1 : ℝ} {ℓ L : Side → ℝ → ℂ}

/-- A frontier point of a disk is one of the two ends or on one of the two banks. -/
theorem frontier_cases {f : SphereMap} (h : Z.fits C f) {q : Sph} (hq : q ∈ frontier C.U) :
    q = C.leave ∨ q = C.enter ∨ ∃ s, q ∈ (Z.across C s).openTrace := by
  obtain ⟨⟨⟨⟨⟨-, hU, hb, -⟩, hc⟩, h0, h1⟩, -⟩, hs⟩ := h
  have hcl : closure C.U ⊆ f '' closure half := closure_minimal (hb.image_eq ▸ image_mono subset_closure)
    ((isClosed_closure.isCompact.image_of_continuousOn hc).isClosed)
  obtain ⟨b, hbm, rfl⟩ := hcl hq.1
  rcases N5_2Fin.closure_half_cases' hbm with h2 | rfl | ⟨x, rfl⟩
  · exact absurd (hU.1.interior_eq.symm ▸ hb.mapsTo h2 : f b ∈ interior C.U) hq.2
  · exact Or.inr (Or.inl h1)
  · rcases lt_trichotomy x 0 with h2 | rfl | h2
    · exact Or.inr (Or.inr ⟨.left, by rw [← hs]; exact ⟨_, ⟨x, by show 0 < (-1 : ℝ) * x; linarith, rfl⟩, rfl⟩⟩)
    · left; rw [← h0]; congr 1
    · exact Or.inr (Or.inr ⟨.right, by rw [← hs]; exact ⟨_, ⟨x, by show 0 < (1 : ℝ) * x; linarith, rfl⟩, rfl⟩⟩)

theorem bank_closure {f : SphereMap} (h : Z.fits C f) (s : Side) : (Z.across C s).openTrace ⊆ closure C.U := by
  obtain ⟨⟨⟨⟨⟨-, -, hb, -⟩, hc⟩, -, -⟩, -⟩, hs⟩ := h
  rw [← hs]
  rintro _ ⟨_, ⟨x, -, rfl⟩, rfl⟩
  have := hc.image_closure (mem_image_of_mem f (N9_8.realPt_mem_closure_half x))
  rwa [hb.image_eq] at this

theorem no_disk (hC : C ∈ Z.disks) (hS : ∀ s, (Z s).Simple) (hs0 : ∀ s, (Z s).start = pt 0)
    (hcon : ∀ c : Curve, c.Simple → ¬ c.trace ⊆ Z.contacts) (hhalf : C.U ⊆ half) (hrim : Disjoint C.U Z.rim)
    (hB : ∀ s, Ban (Z s) (ℓ s) (L s) M M1) (hM : M ≤ 0) {s o : Side} (hso : s ≠ o) {D E : Set ℂ} (hD : IsOpen D) (hE : IsOpen E)
    (hDE : Disjoint D E) (hcov : D ∪ E = (range (L o))ᶜ) {v : ℂ} (hv : v ∈ D) (hvC : kp v ∈ C.U) (hre : v.re < M1)
    (hq : ∀ a ∈ Ioc (0 : ℝ) 1, (kv ((Z s).run a)).re < M → kv ((Z s).run a) ∉ D) : False := by
  obtain ⟨he, hl, hpre, f, hf⟩ := hC
  have hUr : IsRegion C.U := hf.1.1.1.1.2.1
  have hne0 : ∀ x ∈ C.U, x ≠ pt 0 := fun x hx => N57_2Fin.half_ne (hhalf hx)
  have hrun0 : ∀ r, ∀ a ∈ Ioc (0 : ℝ) 1, (Z r).run a ≠ pt 0 := fun r a ha e =>
    ha.1.ne' (hS r ⟨ha.1.le, ha.2⟩ ⟨le_rfl, zero_le_one⟩ (e.trans (hs0 r).symm))
  have htr : ∀ r, (Z r).trace ⊆ Z.rim := fun r => by
    cases r
    · exact subset_union_left
    · exact subset_union_right
  -- the disk is on one side of the bank `o`
  have hWD : kv '' C.U ⊆ D := by
    refine IsPreconnected.subset_left_of_subset_union hD hE hDE ?_ ⟨v, ⟨_, hvC, kv_kp v⟩, hv⟩
      (hUr.2.isPreconnected.image _ fun x hx => (kv_cont (hne0 x hx)).continuousWithinAt)
    rw [hcov]
    rintro _ ⟨x, hx, rfl⟩ ⟨t, ht⟩
    rcases (hB o).pts t with ⟨a, ha, e⟩ | ⟨a, ha, e⟩
    · have h1 : x = (Z o).run a := by rw [← kp_kv (hne0 x hx), ← ht, e, kp_kv (hrun0 o a ha)]
      exact Set.disjoint_left.1 hrim hx (h1 ▸ htr o ⟨a, ⟨ha.1.le, ha.2⟩, rfl⟩)
    · have h1 := kv_re_lt (hhalf hx)
      rw [← ht, e, Complex.ofReal_re] at h1
      linarith
  -- a frontier point far to the left
  obtain ⟨_, ⟨y, hy, rfl⟩, hyf⟩ : (kp '' {z : ℂ | z.re < M1} ∩ frontier C.U).Nonempty := by
    by_contra hno
    have hHm : IsPreconnected (kp '' {z : ℂ | z.re < M1}) := (convex_halfSpace_re_lt M1).isPreconnected.image _ kp_cont.continuousOn
    have hin : kp '' {z : ℂ | z.re < M1} ⊆ C.U := by
      refine IsPreconnected.subset_left_of_subset_union hUr.1 isClosed_closure.isOpen_compl
        (Set.disjoint_left.2 fun x h1 h2 => h2 (subset_closure h1)) (fun x hx => ?_) ⟨_, ⟨v, hre, rfl⟩, hvC⟩ hHm
      by_cases h1 : x ∈ closure C.U
      · left
        by_contra h2
        exact hno ⟨x, hx, h1, by rwa [hUr.1.interior_eq]⟩
      · exact Or.inr h1
    obtain ⟨a, ha, h1⟩ := (hB o).near M1
    have h2 := hin ⟨kv ((Z o).run a), h1 a ⟨ha.1, le_rfl⟩, kp_kv (hrun0 o a ⟨ha.1, ha.2.le⟩)⟩
    exact Set.disjoint_left.1 hrim h2 (htr o ⟨a, ⟨ha.1.le, ha.2.le⟩, rfl⟩)
  -- the parameters of the two ends
  have hlt : ∀ r, C.leave ∈ (Z r).trace := fun r => by cases r; exacts [hl.1, hl.2]
  have het : ∀ r, C.enter ∈ (Z r).trace := fun r => by cases r; exacts [he.1, he.2]
  have hne : C.leave ≠ C.enter := by
    rw [← hf.1.1.2.1, ← hf.1.1.2.2]
    exact fun h => OnePoint.coe_ne_infty _ (hf.1.2 (by simpa [realPt] using N9_8.realPt_mem_closure_half 0 : pt 0 ∈ closure half)
      N4_5.pole_mem_closure_half h)
  set α : Side → ℝ := fun r => (Z r).firstTime {C.leave} with hα
  set β : Side → ℝ := fun r => (Z r).firstTime {C.enter} with hβ
  have a1 : ∀ r, α r ∈ Icc (0 : ℝ) 1 ∧ (Z r).run (α r) = C.leave := fun r => N17_2Step.firstTime_spec (hlt r)
  have b1 : ∀ r, β r ∈ Icc (0 : ℝ) 1 ∧ (Z r).run (β r) = C.enter := fun r => N17_2Step.firstTime_spec (het r)
  have hαβ : ∀ r, α r < β r := fun r => (hpre r).2.2.lt_of_ne fun h => hne (by rw [← (a1 r).2, ← (b1 r).2]; exact congrArg _ h)
  have hop : ∀ r, (Z.across C r).openTrace = (Z r).run '' Ioo (α r) (β r) := fun r =>
    N15_1.openTrace_part' (hS r) (a1 r).1.1 (hαβ r) (b1 r).1.2
  -- the first end is far to the left
  have hfar : C.leave = pt 0 ∨ (kv C.leave).re < M := by
    obtain ⟨r, a, ha, e⟩ : ∃ r, ∃ a ∈ Icc (α r) (β r), (Z r).run a = kp y := by
      rcases frontier_cases hf hyf with h | h | ⟨r, h⟩
      · exact ⟨s, α s, ⟨le_rfl, (hαβ s).le⟩, by rw [h]; exact (a1 s).2⟩
      · exact ⟨s, β s, ⟨(hαβ s).le, le_rfl⟩, by rw [h]; exact (b1 s).2⟩
      · rw [hop r] at h
        obtain ⟨a, ha, e⟩ := h
        exact ⟨r, a, ⟨ha.1.le, ha.2.le⟩, e⟩
    rcases (a1 r).1.1.eq_or_lt with h | h
    · left; rw [← (a1 r).2, ← h]; exact hs0 r
    · right
      rw [← (a1 r).2]
      refine (hB r).early a ⟨h.trans_le ha.1, ha.2.trans (b1 r).1.2⟩ ?_ _ ⟨h, ha.1⟩
      rw [e, kv_kp]; exact hy
  -- an interval of the bank `s` far to the left
  obtain ⟨c, hc, hcM⟩ : ∃ c ∈ Ioc (α s) (β s), ∀ b ∈ Ioo (α s) c, (kv ((Z s).run b)).re < M := by
    rcases hfar with h | h
    · have h0 : α s = 0 := hS s (a1 s).1 ⟨le_rfl, zero_le_one⟩ ((a1 s).2.trans (h.trans (hs0 s).symm))
      obtain ⟨a, ha, h1⟩ := (hB s).near M
      refine ⟨min a (β s), ⟨lt_min (h0 ▸ ha.1) (hαβ s), min_le_right _ _⟩, fun b hb => ?_⟩
      exact h1 b ⟨h0 ▸ hb.1, (hb.2.le.trans (min_le_left _ _))⟩
    · rcases eq_or_ne C.leave (pt 0) with h0 | h0
      · rw [h0] at h
        have h0' : α s = 0 := hS s (a1 s).1 ⟨le_rfl, zero_le_one⟩ ((a1 s).2.trans (h0.trans (hs0 s).symm))
        obtain ⟨a, ha, h1⟩ := (hB s).near M
        refine ⟨min a (β s), ⟨lt_min (h0' ▸ ha.1) (hαβ s), min_le_right _ _⟩, fun b hb => ?_⟩
        exact h1 b ⟨h0' ▸ hb.1, (hb.2.le.trans (min_le_left _ _))⟩
      · have h1 : ContinuousAt (fun b => (kv ((Z s).run b)).re) (α s) :=
          Complex.continuous_re.continuousAt.comp ((kv_cont (x := (Z s).run (α s)) (by rw [(a1 s).2]; exact h0)).comp
            (f := fun t => (Z s).run t) (N17_2Window.continuous_run (Z s)).continuousAt)
        obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 (h1.eventually_lt_const (u := M) (by
          show (kv ((Z s).run (α s))).re < M; rw [(a1 s).2]; exact h))
        refine ⟨min (α s + ε) (β s), ⟨lt_min (by linarith) (hαβ s), min_le_right _ _⟩, fun b hb => h2 ?_⟩
        rw [Real.dist_eq, abs_lt]
        have := hb.2.trans_le (min_le_left _ _)
        constructor <;> linarith [hb.1]
  -- it is in both banks
  have key : ∀ b ∈ Ioo (α s) c, (Z s).run b ∈ Z.contacts := fun b hb => by
    have hb1 : b ∈ Ioc (0 : ℝ) 1 := ⟨(a1 s).1.1.trans_lt hb.1, (hb.2.le.trans hc.2).trans (b1 s).1.2⟩
    have h1 := hcM b hb
    have h2 : (Z s).run b ∈ closure C.U := bank_closure hf s (by rw [hop s]; exact ⟨b, ⟨hb.1, hb.2.trans_le hc.2⟩, rfl⟩)
    have h3 : kv ((Z s).run b) ∉ E := fun h4 => by
      obtain ⟨x, hx, hxC⟩ := mem_closure_iff_nhds.1 h2 _ ((kv_cont (hrun0 s b hb1)).preimage_mem_nhds (hE.mem_nhds h4))
      exact Set.disjoint_left.1 hDE (hWD ⟨x, hxC, rfl⟩) hx
    have h4 : kv ((Z s).run b) ∈ range (L o) := by
      by_contra h5
      exact (hcov.symm.subset h5).elim (hq b hb1 h1) h3
    obtain ⟨t, ht⟩ := h4
    have h6 : (Z s).run b ∈ (Z o).trace := by
      rcases (hB o).pts t with ⟨a, ha, e⟩ | ⟨a, ha, e⟩
      · refine ⟨a, ⟨ha.1.le, ha.2⟩, ?_⟩
        rw [← kp_kv (hrun0 o a ha), ← e, ht, kp_kv (hrun0 s b hb1)]
      · rw [← ht, e, Complex.ofReal_re] at h1; linarith
    have h7 : (Z s).run b ∈ (Z s).trace := ⟨b, ⟨hb1.1.le, hb1.2⟩, rfl⟩
    cases s <;> cases o
    · exact absurd rfl hso
    · exact ⟨h7, h6⟩
    · exact ⟨h6, h7⟩
    · exact absurd rfl hso
  obtain ⟨x, hx1, hx2⟩ := exists_between hc.1
  obtain ⟨y', hy1, hy2⟩ := exists_between hx2
  have hx0 : 0 ≤ x := (a1 s).1.1.trans hx1.le
  have hy3 : y' ≤ 1 := (hy2.le.trans hc.2).trans (b1 s).1.2
  refine hcon _ (N4_5B.simple_part (hS s) hx0 hy1 hy3) ?_
  rw [N15_1.trace_part _ hx0 hy1.le hy3]
  rintro _ ⟨b, hb, rfl⟩
  exact key b ⟨hx1.trans_le hb.1, hb.2.trans_lt hy2⟩

end IGBlueprint.Lib.N72_9Fin.Cut
