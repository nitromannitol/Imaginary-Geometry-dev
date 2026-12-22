import IGBlueprint.Lib.N13_2FinSB
import IGBlueprint.Lib.N13_1FinInt
import IGBlueprint.Lib.N5_4FinSteer

/-!
# Node 13.2: one step along a stub

`one_step`: a chord of a word without marks at the origin, all partial sums at least `avoid k`, reaches with positive
probability every neighborhood of the end of a given stub, inside every neighborhood of the stub.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N13_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_2Fin IGBlueprint.Lib.N13_1Fin
open IGBlueprint.Lib.N5_4Fin (Steer steer_all steer_pos Alive eta_ne_of_alive)
open IGBlueprint.Lib.StrongMarkov (cl cl_mem segment_eq_part GoodSt hull_eq_fillH)
open IGBlueprint.Lib.N17_2Chart (mem_half)
open QuantumZipper (H fwdHull fwdMap)
open InteractingSLE (fillH)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

/-- A stub in the plane. -/
theorem sArc_of_stub {a : Curve} (ha : Stub a) : SArc fun u => value (a.run u) where
  cont := by
    intro u hu
    have h1 : Tendsto a.run (𝓝[Icc 0 1] u) (𝓝 (pt (value (a.run u)))) := by
      rw [ha.pt_val hu]
      exact ((N17_2Window.continuous_run a).tendsto u).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun v => pt (value (a.run v))) (𝓝[Icc 0 1] u) (𝓝 (pt (value (a.run u)))) :=
      h1.congr' (by filter_upwards [self_mem_nhdsWithin] with v hv using (ha.pt_val hv).symm)
    exact OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff.2 h2
  inj := fun u hu v hv e => by
    refine ha.simple hu hv ?_
    rw [← ha.pt_val hu, ← ha.pt_val hv]
    exact congrArg pt e
  zero := by
    show value a.start = 0
    rw [ha.start]; rfl
  mem := fun u hu => by
    have := ha.sub ⟨u, hu, rfl⟩
    rw [← ha.pt_val ⟨hu.1.le, hu.2⟩] at this
    exact mem_half.1 this

theorem tl_legal {k : ℝ} (hk : ordinary k) {S : Shp} {σ : Vals S} (h0 : ∀ s, σ s 0 = 0)
    (hσ : ∀ s j, avoid k ≤ σ s j) : (tl S σ).legal := by
  refine ⟨tl_ordered S σ, fun s r hr => ?_⟩
  have h1 := (S.legal fun s j => (avoid_gt' hk).trans_le (hσ s j)).2 s r hr
  have h2 : (tl S σ).cum s r = (S.word σ).cum s r := by
    rw [cum_list, cum_list, tl_side, S.atSide]
    simp [Shp.side, h0]
  rwa [h2]

/-- The points of the hull of a stage with a simple path are on the path. -/
theorem hull_mem {a : Stage} (ha : a ∈ GoodSt) (hm : Middle a.path) {t : ℝ≥0} (ht : 0 < t) {z : ℂ}
    (hz : z ∈ fwdHull a.toDrive.realDriver t) :
    ∃ θ ∈ Ioo (0 : ℝ) 1, a.path.run '' Icc 0 θ = pt '' (a.η '' Icc 0 t) ∧ pt z ∈ a.path.run '' Icc 0 θ := by
  have hθ := cl_mem a t
  have hseg := segment_eq_part ha.1 ha.2.1 t
  have htr := StrongMarkov.trace_segment ha ht
  rw [hseg, N15_1.trace_part _ le_rfl hθ.1 hθ.2] at htr
  rw [hull_eq_fillH ha] at hz
  have h0 : 0 < cl a t := by
    refine hθ.1.lt_of_ne fun e => ?_
    rw [← e, Icc_self, image_singleton] at htr
    have h1 : a.η '' Icc 0 t ⊆ {0} := fun w hw => by
      have h2 : pt w ∈ pt '' (a.η '' Icc 0 t) := ⟨w, hw, rfl⟩
      rw [← htr] at h2
      have h3 : pt w = pt 0 := h2.trans hm.1.1
      exact pt_injective h3
    have h2 : fillH (a.η '' Icc 0 t) = ∅ := by
      refine InteractingSLE.YuanCharacterisation.fillH_eq_empty_of_subset fun w hw => ?_
      rw [h1 hw]; simp
    rw [h2] at hz
    exact hz
  have h1 : cl a t < 1 := by
    refine hθ.2.lt_of_ne fun e => ?_
    have h2 : pole ∈ a.path.run '' Icc 0 (cl a t) := ⟨1, ⟨zero_le_one, e.ge⟩, hm.1.2.1⟩
    rw [htr] at h2
    obtain ⟨w, -, hw⟩ := h2
    exact OnePoint.coe_ne_infty w hw
  refine ⟨cl a t, ⟨h0, h1⟩, htr, ?_⟩
  have hS := part_stub hm h0 h1
  have hA := sArc_of_stub hS
  have e1 : (fun u => value ((a.path.part 0 (cl a t)).run u)) '' Icc 0 1 = a.η '' Icc 0 t := by
    have h2 : (a.path.part 0 (cl a t)).run '' Icc 0 1 = pt '' (a.η '' Icc 0 t) := by
      rw [← htr, ← N15_1.trace_part _ le_rfl hθ.1 hθ.2]; rfl
    ext w
    constructor
    · rintro ⟨u, hu, rfl⟩
      have h3 : (a.path.part 0 (cl a t)).run u ∈ pt '' (a.η '' Icc 0 t) := by rw [← h2]; exact ⟨u, hu, rfl⟩
      obtain ⟨w, hw, e⟩ := h3
      show value _ ∈ _
      rw [← e]; exact hw
    · intro hw
      have h3 : pt w ∈ (a.path.part 0 (cl a t)).run '' Icc 0 1 := by rw [h2]; exact ⟨w, hw, rfl⟩
      obtain ⟨u, hu, e⟩ := h3
      exact ⟨u, hu, by show value _ = w; rw [e]; rfl⟩
  rw [← e1, hA.fill ⟨zero_le_one, le_rfl⟩] at hz
  obtain ⟨u, hu, rfl⟩ := hz
  have h3 : pt (value ((a.path.part 0 (cl a t)).run u)) ∈ (a.path.part 0 (cl a t)).trace := by
    rw [hS.pt_val ⟨hu.1.le, hu.2⟩]; exact ⟨u, ⟨hu.1.le, hu.2⟩, rfl⟩
  rwa [N15_1.trace_part _ le_rfl hθ.1 hθ.2] at h3

/-- **One step along a stub.** -/
theorem one_step {k : ℝ} (hk : ordinary k) {S : Shp} {σ : Vals S} (h0 : ∀ s, σ s 0 = 0)
    (hσ : ∀ s j, avoid k ≤ σ s j) {a : Curve} (ha : Stub a) {O N : Set Sph} (hO : IsOpen O) (haO : a.trace ⊆ O)
    (hN : IsOpen N) (haN : a.finish ∈ N) :
    chordal k (S.word σ) {c | ∃ t ∈ Ioo (0 : ℝ) 1, c.run t ∈ N ∧ c.run '' Icc 0 t ⊆ O} ≠ 0 := by
  have hA := sArc_of_stub ha
  have hleg := tl_legal hk h0 hσ
  set w := tl S σ with hw
  -- the marks are off a neighborhood of the stub
  set M : Set ℂ := {z | ∃ s, ∃ i : Fin (S.n s), z = ((S.x s i : ℝ) : ℂ)} with hM
  have hMf : M.Finite := by
    refine ((finite_range fun i : Fin (S.n .left) => ((S.x .left i : ℝ) : ℂ)).union
      (finite_range fun i : Fin (S.n .right) => ((S.x .right i : ℝ) : ℂ))).subset ?_
    rintro z ⟨s, i, rfl⟩
    cases s
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨i, rfl⟩
  have hmk : ∀ d, ∀ p ∈ w.atSide d, ((p.1 : ℝ) : ℂ) ∈ M ∧ p.1 ≠ 0 := fun d p hp => by
    rw [hw, tl_side] at hp
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hp
    refine ⟨⟨d, i, rfl⟩, ?_⟩
    have := S.mem d i
    intro h
    have h' : S.x d i = 0 := h
    rw [h'] at this
    have : 0 < d.sign * (0 : ℝ) := this
    simp at this
  set O' : Set ℂ := pt ⁻¹' O ∩ Mᶜ with hO'
  have hO'o : IsOpen O' := (hO.preimage OnePoint.continuous_coe).inter hMf.isClosed.isOpen_compl
  have hsub : (fun u => value (a.run u)) '' Icc 0 1 ⊆ O' := by
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨?_, ?_⟩
    · show pt (value (a.run u)) ∈ O
      rw [ha.pt_val hu]; exact haO ⟨u, hu, rfl⟩
    · rintro ⟨s, i, e⟩
      have hx := S.mem s i
      rcases hu.1.eq_or_lt with h | h
      · have e' : value (a.run u) = 0 := by rw [← h]; exact hA.zero
        rw [show value (a.run u) = _ from e] at e'
        have e2 : S.x s i = 0 := by exact_mod_cast e'
        have : 0 < s.sign * S.x s i := hx
        rw [e2, mul_zero] at this
        exact lt_irrefl _ this
      · have h1 : 0 < (value (a.run u)).im := hA.mem ⟨h, hu.2⟩
        rw [show value (a.run u) = _ from e] at h1
        simp at h1
  have hfin : pt (value (a.run 1)) = a.finish := ha.pt_val ⟨zero_le_one, le_rfl⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 (hN.preimage (OnePoint.continuous_coe (X := ℂ))) (value (a.run 1))
    (by show pt _ ∈ N; rw [hfin]; exact haN)
  obtain ⟨s, hs, U, hU, hU0, m, hm, ε, hε, hst⟩ := steer_arc hA hO'o hsub hρ
  set t : ℝ≥0 := s.toNNReal with ht
  have hts : (t : ℝ) = s := Real.coe_toNNReal _ hs.le
  have ht0 : 0 < t := Real.toNNReal_pos.2 hs
  rw [← hts] at hst
  have hpos := steer_pos hk.1 hleg.1 (fun d p hp => (hmk d p hp).2) hU hU0 (s := t) hε hm fun W hW hf d p hp =>
    (hst W hW hf).1 _ (by simp) fun h => h.2 (hmk d p hp).1
  -- the paths of the steered stages
  have hmid : ∀ᵐ c ∂chordal k w, Middle c := by rw [hw, tl_chordal hk.1 S h0]; exact ae_mid hk hσ
  have hpm := PathMeasurable.aemeasurable_path hk.1 hleg.1
  have hmid' : ∀ᵐ b ∂stageLaw k w, Middle b.path := ae_of_ae_map hpm hmid
  rw [← tl_chordal hk.1 S h0, ← hw]
  refine ((hpos.trans_le (measure_mono_ae ?_)).trans_le (Measure.le_map_apply hpm _)).ne'
  filter_upwards [hmid', N6_4Fin.ae_fine hk.1 hleg] with b hbm hbf hb
  have hg := hbf.good
  have hW : Continuous b.toDrive.realDriver := StrongMarkov.continuous_realDriver hg
  obtain ⟨h1, z, hz, hzh⟩ := hst b.toDrive.realDriver hW fun u hu => by
    have := steer_all hU hg.2.2.1.1 hb u.toNNReal (Real.toNNReal_le_iff_le_coe.2 hu.2)
    rwa [Real.coe_toNNReal u hu.1] at this
  obtain ⟨θ, hθ, hθt, τ, hτ, hτz⟩ := hull_mem hg hbm ht0 hzh
  have hsubO : b.path.run '' Icc 0 θ ⊆ O := by
    rw [hθt]
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    by_contra hcon
    have hlt : (u : ℝ≥0∞) < b.life := by rw [hg.2.1]; exact ENNReal.coe_lt_top
    have h2 := (h1 (b.η u) (hg.1.2.1 u hlt.le) fun h => hcon h.1).1
    exact eta_ne_of_alive hg.1 hg.2.2.1.1 hg.2.2.2 hlt
      (h2.mono u.coe_nonneg (NNReal.coe_le_coe.2 hu.2)) rfl
  have hτN : b.path.run τ ∈ N := by rw [hτz]; exact hball hz
  refine ⟨τ, ⟨hτ.1.lt_of_ne fun e => ?_, hτ.2.trans_lt hθ.2⟩, hτN, (image_mono (Icc_subset_Icc_right hτ.2)).trans hsubO⟩
  rw [← e, show b.path.run 0 = pt 0 from hbm.1.1] at hτz
  have hz0 : z = 0 := (pt_injective hτz).symm
  have : 0 < z.im := hzh.1
  rw [hz0] at this
  simp at this

end IGBlueprint.Lib.N13_2Fin
