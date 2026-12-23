import IGBlueprint.Lib.N11_4ArvDefs
import IGBlueprint.Lib.S2_N11_4FreAsm
import IGBlueprint.Lib.S2_N11_4Check

/-!
# Node 11.4: the arrival at the shape `free` from its parts

`designAt_free_of_steps`: the eight parts of `N11_4ArvDefs` give `DesignAt .free`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Arv

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre

variable {J : Junction} {r : Side → ℝ} {k : Key} {a : ChordData} {b ℓ : Side → ℝ}

theorem SlitChart.pos (C : SlitChart J r k a b ℓ) (s : Side) : 0 < b s := (C.short s).1.trans (C.short s).2

theorem SlitChart.abs_mark (C : SlitChart J r k a b ℓ) (s : Side) : |s.sign * b s| = b s := by
  have := C.pos s
  cases s <;> simp [Side.sign, abs_of_pos this]

/-- Beyond its mark a side reads the weight. -/
theorem SlitChart.read (C : SlitChart J r k a b ℓ) {s : Side} {y : ℝ} (h : b s ≤ y) : a.w.cum s y = r s := by
  rw [cum_eq, C.word s]
  simp [C.abs_mark s, h]

/-- Before its mark a side reads nothing. -/
theorem SlitChart.read_zero (C : SlitChart J r k a b ℓ) {s : Side} {y : ℝ} (h : y < b s) : a.w.cum s y = 0 := by
  rw [cum_eq, C.word s]
  simp [C.abs_mark s, not_le.2 h]

theorem SlitChart.bounded (C : SlitChart J r k a b ℓ) : a.bounded 1 (|r .left| + |r .right| + 1) := by
  intro s
  have h1 : |r s| ≤ |r .left| + |r .right| + 1 := by
    cases s
    · linarith [abs_nonneg (r .right)]
    · linarith [abs_nonneg (r .left)]
  refine ⟨by rw [C.word s]; simp, fun y _ => ?_⟩
  rcases lt_or_ge y (b s) with h | h
  · rw [C.read_zero h, abs_zero]; positivity
  · rwa [C.read h]

theorem SlitChart.legal (C : SlitChart J r k a b ℓ) (hr : ∀ s, -2 < r s) : a.w.legal := by
  refine ⟨C.good.1.1, fun s y _ => ?_⟩
  rcases lt_or_ge y (b s) with h | h
  · rw [C.read_zero h]; norm_num
  · rw [C.read h]; exact hr s

theorem SlitChart.one (C : SlitChart J r k a b ℓ) : a.w.atMostOne := by
  rintro s x ⟨⟨w, hw⟩, -⟩ y ⟨⟨w', hw'⟩, -⟩
  rw [C.word s] at hw hw'
  simp only [List.mem_singleton, Prod.mk.injEq] at hw hw'
  exact hw.1.trans hw'.1.symm

theorem point_eq (hJ : J.OK) : (J.box .free).F.point = J.e.turn (pt 0) :=
  congrArg (fun e => End.turn e (pt 0)) (hJ.models.midBox J.i).side

theorem point_near (J : Junction) (d : ℝ) : J.e.turn (pt 0) ∈ J.e.near d := mem_of_mem_nhds (near_mem_nhds J.e d)

theorem turn_line (e : End) : e.turn (pt 0) ∉ half := by
  intro h
  rcases turn_zero e with h' | h' <;> rw [h'] at h
  · obtain ⟨w, hw, e'⟩ := h
    obtain rfl := OnePoint.coe_injective e'
    exact lt_irrefl _ (show (0 : ℂ).im > 0 from hw)
  · obtain ⟨w, -, e'⟩ := h
    exact OnePoint.coe_ne_infty w e'

theorem isClosed_far (J : Junction) : IsClosed (far J) := (isOpen_near J.e _).isClosed_compl

theorem isClosed_acut (J : Junction) (k : Key) : IsClosed (acut J k) :=
  (((OnePoint.isOpenEmbedding_coe.isOpenMap _ N1_1.isOpen_H).isClosed_compl).union (isClosed_far J)).union
    (isClosed_trace k.2)

theorem ray_abs {s : Side} {y : ℝ} (hy : y ∈ s.ray) : y = s.sign * |y| := by
  have h : 0 < s.sign * y := hy
  cases s
  · have : y < 0 := by simpa [Side.sign] using h
    simp [Side.sign, abs_of_neg this]
  · have : 0 < y := by simpa [Side.sign] using h
    simp [Side.sign, abs_of_pos this]

theorem arrive_opp (e : End) (s : Side) : arriveSide e s.opp = (arriveSide e s).opp := by
  unfold arriveSide
  split_ifs <;> rfl

theorem ray_line {t : Side} {p : Sph} (h : p ∈ t.physicalRay) : p ∉ half := by
  obtain ⟨y, -, rfl⟩ := h
  rintro ⟨w, hw, e⟩
  obtain rfl := OnePoint.coe_injective e
  exact lt_irrefl _ (show ((y : ℂ)).im > 0 from hw)

/-- The images of the closed half plane lie in the closed half plane. -/
theorem SlitChart.cl (C : SlitChart J r k a b ℓ) {u : Sph} (hu : u ∈ closure half) : a.f u ∈ closure half :=
  closure_mono (show a.f '' half ⊆ half from C.good.2.2) (C.good.2.1.2.image_closure (mem_image_of_mem _ hu))

/-- A curve in the outer tube stays within the level `4L`. -/
theorem outer_near (hJ : J.OK) {c : Curve} (h : (J.box .free).F.outer.follows c) (hc : c.trace ⊆ closure half) :
    c.trace ⊆ J.e.near (-(4 * J.L)) := by
  intro p hp
  have h' : (J.A.mid J.i).broad.follows c := by
    have := (hJ.models.midBox J.i).outer
    rw [← this]; exact h
  obtain ⟨i, hi, hpi⟩ := follows_trace h' hp
  exact (hJ.models.midThrough J.i).1.banks i hi ⟨hpi, hc hp⟩

/-- **The arrival at `free` from its eight parts.** -/
theorem designAt_free_of_steps (P1 : SlitStep) (P2 : TopStep) (P3 : ChartStepA) (P4 : MeasStepA) (P5 : GateStepA)
    (P6 : RoomStepA) (P7 : CutStepA) (P8 : CoverStepA) : DesignAt .free := by
  classical
  intro J hJ _ hU r hr N₀ B₀
  obtain ⟨alt, hm, halt⟩ := P4 J hJ r
  obtain ⟨δ₁, H, hδ₁, hH, hG⟩ := P5 J hJ r
  obtain ⟨δ₂, hδ₂, hR⟩ : ∃ δ₂ : ℝ, 0 < δ₂ ∧ ((∀ s, J.e.wallValue (J.p.wall s) ≠ 0 → ∃ c, Uses (J.A.edge J.h s) J.e c) →
      ∀ (k : Key) (a : ChordData) (b ℓ : Side → ℝ), SlitKey J k → SlitDomain J k → SlitChart J r k a b ℓ →
        (J.box .free).X.longer.room a r δ₂) := by
    by_cases h : ∀ s, J.e.wallValue (J.p.wall s) ≠ 0 → ∃ c, Uses (J.A.edge J.h s) J.e c
    · obtain ⟨δ₂, h1, h2⟩ := P6 J hJ hU h r
      exact ⟨δ₂, h1, fun _ => h2⟩
    · exact ⟨1, one_pos, fun h' => absurd h' h⟩
  -- the gates of a key
  let Pr : Key → SphereMap × (Fin 2 → Gate) → Prop := fun k p => ∃ b ℓ : Side → ℝ, SlitChart J r k (alt k) b ℓ ∧
    (∀ N B, (alt k).bounded N B → Partition.validW ⟨alt k, p.1, p.2⟩ N B δ₁) ∧ Placed J b ⟨alt k, p.1, p.2⟩ ∧
    ∀ i, |level ((alt k).f (p.2 i rCenter))| ≤ H
  let G : Key → SphereMap × (Fin 2 → Gate) := fun k => if h : ∃ p, Pr k p then h.choose else default
  have hPr : ∀ x : ArrChord, x.OK J .free r N₀ B₀ → Pr (x.key J .free) (G (x.key J .free)) := by
    intro x ok
    have hk := (P1 J hJ r N₀ B₀ x ok).1
    have hd := P2 J hJ hU _ hk
    obtain ⟨a, b, ℓ, C⟩ := P3 J hJ r hr _ hk hd
    obtain ⟨b', ℓ', C'⟩ := halt _ a b ℓ hk hd C
    obtain ⟨core, gate, h1, h2, h3⟩ := hG _ _ b' ℓ' hk hd C'
    have h : ∃ p, Pr (x.key J .free) p := ⟨(core, gate), b', ℓ', C', h1, h2, h3⟩
    show Pr _ (if h : ∃ p, Pr (x.key J .free) p then h.choose else default)
    rw [dite_eq_left h]
    exact h.choose_spec
  refine ⟨1, |r .left| + |r .right| + 1, min δ₁ δ₂, H, by positivity, lt_min hδ₁ hδ₂, hH, alt, fun k => (G k).1,
    fun k => (G k).2, hm, fun x ok => ?_⟩
  obtain ⟨b, ℓ, C, hv, hp, hl⟩ := hPr x ok
  obtain ⟨hk, hx⟩ := P1 J hJ r N₀ B₀ x ok
  have hd := P2 J hJ hU _ hk
  set k := x.key J .free with hkd
  set Q : Partition 2 := altPart alt (fun k => (G k).1) (fun k => (G k).2) k with hQ
  have hv0 : Partition.validW Q 1 (|r .left| + |r .right| + 1) δ₁ := hv _ _ C.bounded
  obtain ⟨u1, u2, u3⟩ := P7 J hJ r N₀ B₀ x ok hk hx hd Q b ℓ C ⟨_, _, _, hδ₁, hv0⟩ hp
  have hcl : ∀ q ∈ fitDom Q, q ∈ closure half := fitDom_subset_closure hv0
  -- the core stays below the far levels
  have hoff : ∀ q ∈ fitDom Q, Q.d.f q ∉ far J := fun q hq hf => by
    refine disjoint_left.1 (hp.keeps {q} isPreconnected_singleton (singleton_subset_iff.2 (hcl q hq)) ⟨q, rfl, hf⟩ ?_)
      (mem_singleton q) hq
    rintro _ ⟨_, rfl, rfl⟩ h5
    exact hf (near_sub J.e (by linarith [hJ.pos]) h5)
  have hpole : Q.d.f pole = J.e.turn (pt 0) := C.goal.trans (point_eq hJ)
  have hslit : k.2.trace ⊆ arrPath J .free x := by
    obtain ⟨h, -, -, h3, -⟩ := hx.rest
    exact h3 ▸ subset_union_left
  have hhT : halfᶜ ⊆ arrCut J .free x := by
    have ha : (0 : ℝ) < Real.exp (-(J.e.sign * x.height J .free)) := Real.exp_pos _
    intro z hz
    refine ⟨(arrShift J .free x).symm z, Or.inl fun hm => hz ?_, (arrShift J .free x).apply_symm_apply z⟩
    have := (dilationHomeo_mem_half ha ((arrShift J .free x).symm z)).2 hm
    change (arrShift J .free x) ((arrShift J .free x).symm z) ∈ half at this
    rwa [(arrShift J .free x).apply_symm_apply] at this
  refine
    { valid := validW_anti hv0 (min_le_left _ _)
      goal := C.goal
      once := fun u hu h => ?_
      legal := C.legal hr
      one := C.one
      total := fun s => ⟨C.read_zero (C.pos s), by rw [word_total_eq, show Q.d.w.atSide s = _ from C.word s]; simp⟩
      room := fun _ h => room_anti (hR h k _ b ℓ hk hd C) (min_le_right _ _)
      level := hl
      launch := C.launch.trans hx.tip
      cut := ⟨acut J k, isClosed_acut J k, fun p hp => Or.inl (Or.inl hp), C.region, ?_, u1, u2, fun q hq h => ?_⟩
      line := fun s y hy hq => ⟨not_not.1 (hoff _ hq), ?_⟩
      zero := hp.zero
      pole := hp.pole
      shield := fun c _ h0 hc hu => ?_
      cover := P8 J hJ r N₀ B₀ x ok hk hx hd Q b ℓ C ⟨_, _, _, hδ₁, hv0⟩ hp }
  · have h1 : Q.d.f pole = Q.d.f u := hpole.trans ((point_eq hJ).symm.trans h.symm)
    refine C.inj pole pole_mem_closure_half u hu ?_ ?_ h1.symm
    · rw [show (alt k).f IGBlueprint.pole = _ from hpole]; exact fun h => h (point_near J _)
    · rw [show (alt k).f IGBlueprint.pole = _ from hpole]; exact fun h => turn_line J.e (hk.half h)
  · rw [hpole]; exact Or.inl (Or.inl (turn_line J.e))
  · refine hoff q hq (closure_minimal ?_ (isClosed_far J) h)
    rintro p ⟨(hp | hp) | hp, hn⟩
    · exact absurd (hhT hp) hn
    · exact hp
    · obtain ⟨q', hq', rfl⟩ := hslit hp
      exact absurd (show arrShift J .free x q' ∈ arrCut J .free x from mem_image_of_mem _ (Or.inr (Or.inr hq'))) hn
  · rcases hp.rail s y hy hq with h | ⟨h, h'⟩
    · left
      have h1 := (C.outer s |y| h).1
      rw [← ray_abs hy] at h1
      have h2 := u3 s y hy hq h
      refine ⟨h2, ?_, fun e => ?_, fun e => ?_, C.read h.le⟩
      · rintro ⟨p, hp | hp, e⟩
        · have h3 := hx.flank (arriveSide J.e s.opp) ⟨mem_image_of_mem _ hp, e ▸ not_not.1 (hoff _ hq)⟩
          rw [show arrShift J .free x p = Q.d.f (realPt y) from e, arrive_opp] at h3
          exact ray_off _ h1 h3
        · exact h2 (e ▸ mem_image_of_mem _ hp)
      · refine ray_line h1 (hk.half ?_)
        rw [show (alt k).f (realPt y) = k.2.start from e.trans hx.tip.symm]
        exact mem_image_of_mem _ ⟨le_rfl, zero_le_one⟩
      · exact (ray_ends J.e _ h1).1 (e.trans ok.goal)
    · exact Or.inr ⟨h', C.read_zero h⟩
  · have h1 : ContinuousOn Q.d.f c.trace := C.good.2.1.2.mono hc
    have h2 : (c.map Q.d.f).trace = Q.d.f '' c.trace := N53_2Fin.trace_map_on h1
    have h3 : (c.map Q.d.f).trace ⊆ closure half := by
      rw [h2]; rintro _ ⟨u, hu, rfl⟩; exact C.cl (hc hu)
    refine hp.holds c.trace (isPreconnected_Icc.image _ (N11_3Fin.run_cont c)) hc
      (h0 ▸ mem_image_of_mem _ ⟨le_rfl, zero_le_one⟩) ?_
    show Q.d.f '' c.trace ⊆ _
    rw [← h2]
    exact outer_near hJ hu.2 h3

end Lib.N11_4Arv
end IGBlueprint
