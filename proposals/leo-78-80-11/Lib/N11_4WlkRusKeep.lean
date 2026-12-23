import IGBlueprint.Lib.N11_4WlkRusChd
import IGBlueprint.Lib.S2_N11_4FreWin
import IGBlueprint.Lib.N11_4WlkChd
import IGBlueprint.Lib.N11_4WlkFrC

/-!
# Node 11.4, the departure of the redrawn chord, part R9: the gate keeps off the later parts of the flanks

After its first visit of the level `20L` a flank may come back to the level `5L`. These later parts are not cut out of
the alternative domain. `keep_off`: the image of the gate and of the common part keeps off them.

Copy of `N11_4RusKeep` for a walk, written by `scratch/F114K/go2.py`: `Fit J` for `Fit J`, `Chd` for `x.OK J .redraw`, the level `6L`
for `5L`; the proofs are the same.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Wlk.Rus

open IGBlueprint.Lib.N11_4Rus

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4Rdg

variable {J : Junction} {x : DepChord} {r : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ} {P : Set Sph}
  {r₀ ε : ℝ} {K₁ U₀ S U : Set Sph} {a : ChordData} {b ℓ : Side → ℝ} {k : Key}

/-! ### The alternative chart -/

theorem cut_closed (D : FreeDomain J r₀ K₁ U₀ S) (k : Key) : IsClosed (rcut J K₁ k) :=
  isClosed_keyCut (N17_2Far.isOpen_half.isClosed_compl.union D.closed) _ _

theorem U_off (R : RedrawDomain J r₀ K₁ U₀ S k U) : U ⊆ (rcut J K₁ k)ᶜ := by
  obtain ⟨z, -, e⟩ := R.comp
  rw [e]
  exact connectedComponentIn_subset _ _

theorem U_open (D : FreeDomain J r₀ K₁ U₀ S) (R : RedrawDomain J r₀ K₁ U₀ S k U) : IsOpen U := by
  obtain ⟨z, -, e⟩ := R.comp
  rw [e]
  exact (cut_closed D k).isOpen_compl.connectedComponentIn

theorem U_win (D : FreeDomain J r₀ K₁ U₀ S) (R : RedrawDomain J r₀ K₁ U₀ S k U) : U ⊆ Win J := fun _ hp =>
  off_cut_win D fun h => region_sub D (R.sub hp) (Or.inr h)

theorem alt_in (C : RedrawChart J r r₀ K₁ ε k U a b ℓ) {u : Sph} (hu : u ∈ half) : a.f u ∈ U :=
  (show a.f '' half = U from C.region) ▸ mem_image_of_mem _ hu

theorem alt_cl (C : RedrawChart J r r₀ K₁ ε k U a b ℓ) {u : Sph} (hu : u ∈ closure half) : a.f u ∈ closure U := by
  have h : a.f '' half = U := C.region
  rw [← h]
  exact C.good.2.1.2.image_closure (mem_image_of_mem _ hu)

theorem alt_ex (C : RedrawChart J r r₀ K₁ ε k U a b ℓ) {p : Sph} (hp : p ∈ closure U) : ∃ u ∈ closure half, a.f u = p := by
  have h := N77_3Fin.closure_eq C.good.2.1
  rw [show a.region = U from C.region] at h
  rw [h] at hp
  exact hp

/-- The alternative chart sends the line to the cut. -/
theorem alt_line (D : FreeDomain J r₀ K₁ U₀ S) (R : RedrawDomain J r₀ K₁ U₀ S k U)
    (C : RedrawChart J r r₀ K₁ ε k U a b ℓ) {u : Sph} (hu : u ∈ closure half) (hn : u ∉ half) : a.f u ∈ rcut J K₁ k := by
  have h : a.region = U := C.region
  refine boundary_mem_cut (cut_closed D k) (fun p hp => Or.inl (Or.inl hp)) (h ▸ R.comp) C.good.2.1 ?_ hu hn
  have h1 : a.f pole = (J.box .free).F.box.F ⟨r₀, 0⟩ := C.goal.trans D.launch
  rw [h1]
  refine Or.inl (Or.inr (D.block ⟨⟨r₀, 0⟩, ⟨⟨le_rfl, D.range.2.le.trans (by norm_num)⟩, ?_⟩, rfl⟩))
  show |(0 : ℝ)| ≤ 8 / 5
  norm_num

theorem alt_zero (hJ : Fit J) (C : RedrawChart J r r₀ K₁ ε k U a b ℓ) : a.f (pt 0) = J.e.turn (pt 0) :=
  C.launch.trans (congrArg (fun e => End.turn e (pt 0)) (hJ.box).side)

theorem end_off (D : FreeDomain J r₀ K₁ U₀ S) : J.e.turn (pt 0) ∉ K₁ := fun h => disjoint_left.1 D.hull_off D.base h

/-- The points of the first parts of the flanks. -/
theorem seg_cases {u : Sph} (hu : u ∈ seg ℓ) : u = pt 0 ∨ ∃ s : Side, ∃ y ∈ s.ray, |y| < ℓ s ∧ u = realPt y := by
  obtain ⟨y, hy, rfl⟩ := hu
  rcases lt_trichotomy y 0 with h | h | h
  · exact Or.inr ⟨.left, y, by show 0 < (-1 : ℝ) * y; linarith, by rw [abs_of_neg h]; linarith [hy.1], rfl⟩
  · subst h
    exact Or.inl (by simp [realPt])
  · exact Or.inr ⟨.right, y, by show 0 < (1 : ℝ) * y; linarith, by rw [abs_of_pos h]; exact hy.2, rfl⟩

theorem seg_mk (h : ∀ s, 0 < ℓ s) {s : Side} {y : ℝ} (hy : y ∈ s.ray) (hl : |y| < ℓ s) : realPt y ∈ seg ℓ := by
  have h1 : 0 < s.sign * y := hy
  refine ⟨y, ?_, rfl⟩
  cases s
  · have h2 : y < 0 := by simpa [Side.sign] using h1
    rw [abs_of_neg h2] at hl
    exact ⟨by linarith, h2.trans (h _)⟩
  · have h2 : 0 < y := by simpa [Side.sign] using h1
    rw [abs_of_pos h2] at hl
    exact ⟨by linarith [h .left], hl⟩

theorem seg_zero (C : RedrawChart J r r₀ K₁ ε k U a b ℓ) : pt 0 ∈ seg ℓ :=
  ⟨0, ⟨by linarith [(C.short .left).1], (C.short .right).1⟩, by simp [realPt]⟩

theorem seg_real {s : Side} {y : ℝ} (hy : y ∈ s.ray) (h : realPt y ∈ half ∪ seg ℓ) : |y| < ℓ s := by
  rcases h with h | h
  · exact absurd h (real_not_half y)
  · rcases seg_cases h with e | ⟨s', y', hy', hl, e⟩
    · have e1 : y = 0 := by exact_mod_cast OnePoint.coe_injective e
      have h1 : 0 < s.sign * y := hy
      rw [e1, mul_zero] at h1
      exact absurd h1 (lt_irrefl _)
    · obtain rfl := real_inj e
      obtain rfl := ray_side hy hy'
      exact hl

theorem seg_cl {q : Sph} (hq : q ∈ half ∪ seg ℓ) : q ∈ closure half := by
  rcases hq with h | h
  · exact subset_closure h
  · exact (seg_boundary h).1

/-- The chart sends the half plane and the first parts of the flanks off the fixed cut. -/
theorem alt_off (hJ : Fit J) (D : FreeDomain J r₀ K₁ U₀ S) (R : RedrawDomain J r₀ K₁ U₀ S k U)
    (C : RedrawChart J r r₀ K₁ ε k U a b ℓ) {q : Sph} (hq : q ∈ half ∪ seg ℓ) : a.f q ∉ K₁ := by
  rcases hq with h | h
  · exact fun hk => region_sub D (R.sub (alt_in C h)) (Or.inr hk)
  · rcases seg_cases h with rfl | ⟨s, y, hy, hl, rfl⟩
    · rw [alt_zero hJ C]
      exact end_off D
    · exact (C.shore s y hy hl).2.2.1

theorem alt_win (hJ : Fit J) (D : FreeDomain J r₀ K₁ U₀ S) (R : RedrawDomain J r₀ K₁ U₀ S k U)
    (C : RedrawChart J r r₀ K₁ ε k U a b ℓ) {q : Sph} (hq : q ∈ half ∪ seg ℓ) : a.f q ∈ J.e.near (-(20 * J.L)) :=
  win_sub hJ (off_cut_win D (alt_off hJ D R C hq))

theorem U_cl (D : FreeDomain J r₀ K₁ U₀ S) (R : RedrawDomain J r₀ K₁ U₀ S k U) : closure U ⊆ closure half :=
  closure_mono fun _ hp => by_contra fun h => region_sub D (R.sub hp) (Or.inl h)

/-- Over the hull the chart is seen from the half plane and the first parts of the flanks. -/
theorem over_hull (D : FreeDomain J r₀ K₁ U₀ S) (hS : S ⊆ J.e.near (-(6 * J.L))) (C : RedrawChart J r r₀ K₁ ε k U a b ℓ)
    {u : Sph} (hu : u ∈ closure half) (h : a.f u ∈ S) : u ∈ half ∪ seg ℓ := by
  by_contra k
  rcases C.rest u hu (fun h => k (Or.inl h)) fun h => k (Or.inr h) with h1 | h1
  · exact disjoint_left.1 D.hull_off h h1
  · exact h1 (hS h)

/-! ### The later parts of the flanks -/

/-- **A flank with a shield**: `γ`, whose part up to `β` is the part in the key; from `β` on it is beyond `5L`. -/
theorem bar_arc (ok : Chd J x r N₀ B₀) (hf : FlankFacts J P x) (hJ : Fit J) {t : Side}
    (ht : J.e.wallValue (J.p.wall t) ≠ 0) : ∃ (γ : ℝ → Sph) (β : ℝ), ContinuousOn γ (Icc 0 1) ∧ InjOn γ (Icc 0 1) ∧
      γ '' Icc 0 1 = flk J x t ∧ γ 0 = J.e.turn (pt 0) ∧ β ∈ Icc (0 : ℝ) 1 ∧ bar J (x.key J) t = γ '' Icc 0 β ∧
      γ β ∉ Win J ∧ ∀ c ∈ Icc β 1, γ c ∉ J.e.near (-(6 * J.L)) := by
  obtain ⟨γ, hγ, hγi, hγt, hγ0⟩ := flank_arc ok hf ht
  obtain ⟨-, -, g, hg, hgi, hgt, hg0, hg1, -⟩ := hf.arc t ht
  obtain ⟨hs1, hs2⟩ := hf.sub t ht
  obtain ⟨β, hβ, h1, h2⟩ := sub_arc hγ hγi hg hgi (by rw [hgt, hγt]; exact hs1) (hg0.trans hγ0.symm)
  have hL := hJ.pos
  refine ⟨γ, β, hγ, hγi, hγt, hγ0, hβ, hgt.symm.trans h1, fun h => hg1 (h2 ▸ near_sub _ (by linarith) h), fun c hc h => ?_⟩
  rcases hc.1.eq_or_lt with rfl | hlt
  · exact hg1 (h2 ▸ near_sub _ (by linarith) h)
  · have hc1 : c ∈ Icc (0 : ℝ) 1 := ⟨hβ.1.trans hc.1, hc.2⟩
    refine hs2 ⟨hγt ▸ mem_image_of_mem _ hc1, fun hb => ?_⟩ h
    rw [← hgt, h1] at hb
    obtain ⟨c', hc', e⟩ := hb
    have := hγi ⟨hc'.1, hc'.2.trans hβ.2⟩ hc1 e
    linarith [hc'.2]

theorem shore_shield {t : Side} (ht : J.e.wallValue (J.p.wall t) ≠ 0) : shoreOf J k t = bar J k t := ite_eq_right ht

theorem shore_wall {t : Side} (ht : J.e.wallValue (J.p.wall t) = 0) : shoreOf J k t = closure t.physicalRay := ite_eq_left ht

/-- The first parts of the flanks of the key keep off the later parts of the flanks. -/
theorem seg_no_tail (hJ : Fit J) (hk : KeyFits J K₁ x) (D : FreeDomain J r₀ K₁ U₀ S)
    (hS : S ⊆ J.e.near (-(6 * J.L))) (R : RedrawDomain J r₀ K₁ U₀ S (x.key J) U)
    (C : RedrawChart J r r₀ K₁ ε (x.key J) U a b ℓ) {t : Side} (ht : J.e.wallValue (J.p.wall t) ≠ 0)
    {γ : ℝ → Sph} {β : ℝ} (hγi : InjOn γ (Icc 0 1)) (hγt : γ '' Icc 0 1 = flk J x t) (hβ : β ∈ Icc (0 : ℝ) 1)
    (hb : bar J (x.key J) t = γ '' Icc 0 β) (hw : γ β ∉ Win J) (hfar : ∀ c ∈ Icc β 1, γ c ∉ J.e.near (-(6 * J.L)))
    {u : Sph} (hu : u ∈ seg ℓ) {c : ℝ} (hc : c ∈ Icc β 1) : a.f u ≠ γ c := by
  intro e
  have hc1 : c ∈ Icc (0 : ℝ) 1 := ⟨hβ.1.trans hc.1, hc.2⟩
  rcases seg_cases hu with rfl | ⟨s, y, hy, hl, rfl⟩
  · rw [alt_zero hJ C] at e
    exact hfar c hc (e ▸ hS D.base)
  · obtain ⟨h1, h2, -, h4⟩ := C.shore s y hy hl
    by_cases hst : departSide J.e s = t
    · rw [hst, shore_shield ht, hb, e] at h1
      obtain ⟨c', hc', e'⟩ := h1
      have h5 := hγi ⟨hc'.1, hc'.2.trans hβ.2⟩ hc1 e'
      have h6 : c = β := le_antisymm (h5 ▸ hc'.2) hc.1
      rw [e, h6] at h2
      exact hw h2
    · refine h4 (hk.apart _ _ (U_cl D R (alt_cl C (N2_9.realPt_mem_closure_half y))) h2 h1 ?_)
      rw [← side_ne (Ne.symm hst), ← hγt, e]
      exact mem_image_of_mem _ hc1

/-- **The gate and the common part keep off the later parts of the flanks.** -/
theorem fit_no_tail (hJ : Fit J) (hk : KeyFits J K₁ x) (D : FreeDomain J r₀ K₁ U₀ S)
    (hS : S ⊆ J.e.near (-(6 * J.L))) (R : RedrawDomain J r₀ K₁ U₀ S (x.key J) U) {Q : Partition 1}
    (C : RedrawChart J r r₀ K₁ ε (x.key J) U Q.d b ℓ) (hp : Placed J K₁ S ℓ Q) {t : Side}
    (ht : J.e.wallValue (J.p.wall t) ≠ 0) {γ : ℝ → Sph} {β : ℝ} (hγ : ContinuousOn γ (Icc 0 1)) (hγi : InjOn γ (Icc 0 1))
    (hγt : γ '' Icc 0 1 = flk J x t) (hβ : β ∈ Icc (0 : ℝ) 1) (hb : bar J (x.key J) t = γ '' Icc 0 β) (hw : γ β ∉ Win J)
    (hfar : ∀ c ∈ Icc β 1, γ c ∉ J.e.near (-(6 * J.L))) {q : Sph} (hq : q ∈ fitDom Q) {c : ℝ} (hc : c ∈ Icc β 1) :
    Q.d.f q ≠ γ c := by
  intro e
  rcases hp.fit hq with hqh | hqs
  swap
  · exact seg_no_tail hJ hk D hS R C ht hγi hγt hβ hb hw hfar hqs hc e
  have hUo := U_open D R
  have hsub : Icc β c ⊆ Icc (0 : ℝ) 1 := fun u hu => ⟨hβ.1.trans hu.1, hu.2.trans hc.2⟩
  -- the last point before `c` outside the domain
  set Z : Set ℝ := Icc β c ∩ γ ⁻¹' Uᶜ with hZ
  have hZc : IsClosed Z := (hγ.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc hUo.isClosed_compl
  have hZn : Z.Nonempty := ⟨β, ⟨le_rfl, hc.1⟩, fun h => hw (U_win D R h)⟩
  have hZb : BddAbove Z := bddAbove_Icc.mono inter_subset_left
  have h0 : sSup Z ∈ Z := hZc.csSup_mem hZn hZb
  set c₀ := sSup Z with hc0
  have hcU : γ c ∈ U := e ▸ alt_in C hqh
  have hlt : c₀ < c := lt_of_le_of_ne h0.1.2 fun h => h0.2 (h ▸ hcU)
  set G : Set Sph := γ '' Ioc c₀ c with hG
  have hGU : G ⊆ U := by
    rintro _ ⟨u, hu, rfl⟩
    by_contra h
    exact absurd (le_csSup hZb ⟨⟨h0.1.1.trans hu.1.le, hu.2⟩, h⟩) (not_le.2 hu.1)
  have hGc : IsPreconnected G := isPreconnected_Ioc.image _ (hγ.mono fun u hu => hsub ⟨h0.1.1.trans hu.1.le, hu.2⟩)
  have hreg : Q.d.region = U := C.region
  have hW0 := preimage_conn C.good.2.1 C.good.2.2 hGc (hreg.symm ▸ hGU)
  set W0 : Set Sph := half ∩ Q.d.f ⁻¹' G with hW0d
  have hWh : closure W0 ⊆ closure half := closure_mono inter_subset_left
  have hcont : ContinuousOn Q.d.f (closure W0) := C.good.2.1.2.mono hWh
  have hoff : ∀ v ∈ closure W0, Q.d.f v ∈ off6 J K₁ := by
    have hcl : IsClosed (off6 J K₁) := D.closed.union (isOpen_near J.e _).isClosed_compl
    intro v hv
    have h1 := hcont.image_closure (mem_image_of_mem _ hv)
    refine hcl.closure_subset (closure_mono ?_ h1)
    rintro _ ⟨w, ⟨-, u, hu, e1⟩, rfl⟩
    exact Or.inr (e1 ▸ hfar u ⟨h0.1.1.trans hu.1.le, hu.2.trans hc.2⟩)
  -- the point of the line over it
  have hlim : γ c₀ ∈ Q.d.f '' closure W0 := by
    have hcomp : IsCompact (Q.d.f '' closure W0) := isClosed_closure.isCompact.image_of_continuousOn hcont
    have h1 : γ c₀ ∈ closure G := by
      have h2 : ContinuousWithinAt γ (Ioc c₀ c) c₀ :=
        (hγ c₀ (hsub h0.1)).mono fun u hu => hsub ⟨h0.1.1.trans hu.1.le, hu.2⟩
      refine h2.mem_closure_image ?_
      rw [closure_Ioc hlt.ne]
      exact ⟨le_rfl, hlt.le⟩
    refine hcomp.isClosed.closure_subset (closure_mono ?_ h1)
    intro p hp1
    obtain ⟨v, hv, e1⟩ : p ∈ Q.d.f '' half := by
      rw [show Q.d.f '' half = U from hreg]
      exact hGU hp1
    exact ⟨v, subset_closure ⟨hv, show Q.d.f v ∈ G from e1 ▸ hp1⟩, e1⟩
  obtain ⟨u, hu, e1⟩ := hlim
  have hun : u ∉ half := fun h => h0.2 (e1 ▸ alt_in C h)
  have hus : u ∉ seg ℓ := fun h => seg_no_tail hJ hk D hS R C ht hγi hγt hβ hb hw hfar h ⟨h0.1.1, h0.1.2.trans hc.2⟩ e1
  refine disjoint_left.1 (hp.keeps (closure W0) hW0.closure hWh ⟨u, hu, hun, hus⟩ ?_) (subset_closure ⟨hqh, ?_⟩) hq
  · rintro _ ⟨v, hv, rfl⟩
    exact hoff v hv
  · show Q.d.f q ∈ G
    exact e ▸ ⟨c, ⟨hlt, le_rfl⟩, rfl⟩

/-- **The second clause of `UseStep`.** -/
theorem keep_off (hJ : Fit J) (ok : Chd J x r N₀ B₀) (hf : FlankFacts J P x) (hk : KeyFits J K₁ x)
    (D : FreeDomain J r₀ K₁ U₀ S) (hS : S ⊆ J.e.near (-(6 * J.L))) (R : RedrawDomain J r₀ K₁ U₀ S (x.key J) U)
    {Q : Partition 1} (C : RedrawChart J r r₀ K₁ ε (x.key J) U Q.d b ℓ) (hp : Placed J K₁ S ℓ Q) :
    ∀ q ∈ fitDom Q, Q.d.f q ∉ closure (depCut J .redraw x \ rcut J K₁ (x.key J)) := by
  intro q hq
  have key : ∀ t, ∃ Z : Set Sph, IsClosed Z ∧ flk J x t \ rcut J K₁ (x.key J) ⊆ Z ∧ Q.d.f q ∉ Z := by
    intro t
    by_cases ht : J.e.wallValue (J.p.wall t) = 0
    · refine ⟨(J.e.near (-(20 * J.L)))ᶜ, (isOpen_near _ _).isClosed_compl, ?_, fun h => h (alt_win hJ D R C (hp.fit hq))⟩
      rintro p ⟨h1, h2⟩ h3
      exact h2 (Or.inl (Or.inl (physicalRay_compl_half t ((hf.wall t ht).1 ⟨h1, h3⟩))))
    · obtain ⟨γ, β, h1, h2, h3, -, h5, h6, h7, h8⟩ := bar_arc ok hf hJ ht
      refine ⟨γ '' Icc β 1, (isCompact_Icc.image_of_continuousOn (h1.mono (Icc_subset_Icc_left h5.1))).isClosed, ?_, ?_⟩
      · rintro p ⟨hp1, hp2⟩
        rw [← h3] at hp1
        obtain ⟨c, hc, rfl⟩ := hp1
        refine mem_image_of_mem _ ⟨not_lt.1 fun hlt => hp2 (Or.inr (mem_iUnion.2 ⟨t, ?_⟩)), hc.2⟩
        show γ c ∈ bar J (x.key J) t
        rw [h6]
        exact mem_image_of_mem _ ⟨hc.1, hlt.le⟩
      · rintro ⟨c, hc, e⟩
        exact fit_no_tail hJ hk D hS R C hp ht h1 h2 h3 h5 h6 h7 h8 hq hc e.symm
  choose Z hZ1 hZ2 hZ3 using key
  have hsub : depCut J .redraw x \ rcut J K₁ (x.key J) ⊆ Z .left ∪ Z .right := by
    rintro p ⟨h1, h2⟩
    rw [cut_eq] at h1
    rcases h1 with h1 | h1
    · exact absurd (Or.inl (Or.inl h1)) h2
    · obtain ⟨t, h⟩ := mem_iUnion.1 h1
      cases t
      · exact Or.inl (hZ2 _ ⟨h, h2⟩)
      · exact Or.inr (hZ2 _ ⟨h, h2⟩)
  intro h
  rcases closure_minimal hsub ((hZ1 _).union (hZ1 _)) h with h | h
  · exact hZ3 _ h
  · exact hZ3 _ h

end Lib.N11_4Wlk.Rus
end IGBlueprint
