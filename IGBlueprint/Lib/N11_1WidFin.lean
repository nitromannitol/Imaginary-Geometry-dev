import IGBlueprint.Lib.N11_1FinFin
import IGBlueprint.Lib.N11_1WidGDefs
import IGBlueprint.Lib.N11_1WidFinD

/-!
# Node 11.1 for wider gates: `Finish`

`finish : Finish`. Two curves which follow each other in the common domain have the same confined records.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory
open Set
open Filter
open Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.Wid.N11_1FinFin

open IGBlueprint.Lib.N11_1FinFin

variable [Tall]

open IGBlueprint
open IGBlueprint.Lib.N11_1FinGeo hiding center_box ct_center gate_pt gate_rail gf gf_eq gf_mem gp
  gp_up mem_nearby nc_gf place_eq rect_eq withRails_eq zn
open IGBlueprint.Lib.Wid.N11_1FinGeo
open IGBlueprint.Lib.N11_1FinDefs hiding CapDensity Finish Row Start Starts Starts.bij Starts.bij'
  Starts.casesOn Starts.cont Starts.gen Starts.map Starts.mk Starts.rec Starts.recOn Starts.wall
  Starts.word Starts.zero initial joint lf obs pushT slab
open IGBlueprint.Lib.Wid.N11_1FinDefs

variable {n N : ℕ} {k δ B : ℝ} {C : Comparison n} {s : Twin} {m : SphereMap}

/-- A point of the common domain in the two charts. -/
theorem dom_point (hm : Starts C s m) {z : ℂ} (hz : z ∈ s.dom) :
    m (pt z) ∈ closure half ∧ ∀ t, (C.A t).core (m (pt z)) = pt (s.E t z) := by
  rcases hz with hz | ⟨x, hx, rfl⟩
  · refine ⟨subset_closure (hm.bij.mapsTo (mem_image_of_mem _ hz)), fun t => ?_⟩
    rw [← hm.map t z hz, Twin.E, ite_eq_left (show 0 < z.im from hz)]
  · refine ⟨hm.bij'.mapsTo (mem_shut.2 (Complex.ofReal_im x).ge), fun t => ?_⟩
    have h1 : s.E t (x : ℂ) = ((s.b t x : ℝ) : ℂ) := by
      rw [Twin.E, ite_eq_right (by rw [Complex.ofReal_im]; exact lt_irrefl _), Complex.ofReal_re]
    rw [h1]
    exact (hm.wall t x hx).symm

/-- The points of the closed common part off the wall, except the pole, are in the common domain. -/
theorem point_dom (hm : Starts C s m) (t : Bool) {q : Sph} (hq : q ∈ closure half)
    (hw : (C.A t).core q ∉ (C.A t).wall) (hp : (C.A t).core q ≠ pole) : ∃ z ∈ s.dom, m (pt z) = q := by
  by_cases hh : q ∈ half
  · obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := hm.bij.surjOn hh
    exact ⟨z, Or.inl hz, e⟩
  · obtain ⟨p, hpc, rfl⟩ := hm.bij'.surjOn hq
    have hpn : p ∉ half := fun h => hh (hm.bij.mapsTo h)
    rcases hm.gen t p ⟨hpc, hpn⟩ hw with ⟨x, hx, rfl⟩ | ⟨rfl, h⟩
    · exact ⟨x, Or.inr ⟨x, hx, rfl⟩, rfl⟩
    · exact absurd (h t) hp

variable {a b : Stage} {γ γ' : ℝ → Sph} {ρ ρ' : ℝ → ℝ≥0} {σ σ' : ℝ≥0 → ℝ}

/-- A path of a stage in the core chart of a partition. -/
theorem leg {P : Partition n} (hP : P.valid N B δ) (h : Par a γ ρ σ) (ha : a.generated)
    (hi : InjOn a.η {t : ℝ≥0 | (t : ℝ≥0∞) < a.life}) :
    N11_1FinFin.Leg (closure half) P.core P.wall P.excluded γ where
  cont := core_cont hP
  inj := core_inj hP
  wall := wall_closed hP
  sub := wall_sub hP
  path := h.cont
  simple v hv w hw e := by
    rw [(h.val v hv).1, (h.val w hw).1] at e
    exact h.rmono.injOn hv hw (hi (h.val v hv).2 (h.val w hw).2 (pt_inj e))
  stay _ hu hm := stay_core hP h.cont (h.start ha) h.shut h.ne_pole hu hm

/-- The relation `follows` on the clocks of the paths. -/
theorem fw (hm : Starts C s m) (t : Bool) (hP : (C.A t).valid N B δ) (h : Par a γ ρ σ)
    (h' : Par b γ' ρ' σ') (ha : a.generated) (hf : s.follows t a b) :
    Fw (closure half) (C.A t).core (C.A (!t)).core (C.A t).wall γ γ' := by
  intro u hu hw
  have huI : u ∈ unitInterval := Ico_subset_Icc_self hu
  have hsub : ∀ v ∈ Icc 0 u, v ∈ Ico (0 : ℝ) 1 := fun v hv => ⟨hv.1, hv.2.trans_lt hu.2⟩
  have hK := stay_core hP h.cont (h.start ha) h.shut h.ne_pole huI
    fun v hv hvu => hw v ⟨hv.1, hvu.le⟩
  have hle : ∀ v ∈ Icc 0 u, ρ v ≤ ρ u := fun v hv => h.rmono.monotoneOn (hsub v hv) hu hv.2
  obtain ⟨φ, f0, f1, f2, f3, f4⟩ := hf (ρ u) (h.val u hu).2 (by
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨g1, g2⟩ := h.smem r ((ENNReal.coe_le_coe.2 hr.2).trans_lt (h.val u hu).2)
    have g3 : σ r ∈ Icc 0 u := ⟨g1.1, by
      by_contra hlt
      have := h.rmono hu g1 (not_le.1 hlt)
      rw [g2] at this
      exact absurd hr.2 (not_le.2 this)⟩
    obtain ⟨q, hq, e⟩ := hK _ g3
    obtain ⟨z, hz, rfl⟩ := point_dom hm t hq (by rw [e]; exact hw _ g3)
      (by rw [e]; exact h.ne_pole _ g1)
    refine ⟨z, hz, pt_inj ?_⟩
    rw [← (dom_point hm hz).2 t, e, (h.val _ g1).1, g2])
  have h0u : (0 : ℝ≥0) ≤ ρ u := zero_le
  have hφ : ∀ v ∈ Icc 0 u, (φ (ρ v) : ℝ≥0∞) < b.life := fun v hv =>
    (ENNReal.coe_le_coe.2 (f1.monotoneOn ⟨zero_le, hle v hv⟩ ⟨h0u, le_rfl⟩ (hle v hv))).trans_lt f3
  have hρ : ∀ v ∈ Icc 0 u, ρ v ∈ Icc 0 (ρ u) := fun v hv => ⟨zero_le, hle v hv⟩
  refine ⟨fun v => σ' (φ (ρ v)), ⟨?_, ?_, ?_, ?_⟩, (h'.smem _ (hφ u ⟨hu.1, le_rfl⟩)).1.2⟩
  · beta_reduce
    rw [h.zero, f0, h'.zero']
  · intro v hv w hw hvw
    exact h'.smono (hφ v hv) (hφ w hw) (f1 (hρ v hv) (hρ w hw) (h.rmono (hsub v hv) (hsub w hw) hvw))
  · exact h'.scont.comp (f2.comp (h.rcont.mono hsub) hρ) hφ
  · intro v hv
    obtain ⟨z, hz, e1, e2⟩ := f4 (ρ v) (hle v hv)
    obtain ⟨d1, d2⟩ := dom_point hm hz
    obtain ⟨g1, g2⟩ := h'.smem _ (hφ v hv)
    refine ⟨_, d1, ?_, ?_⟩
    · rw [d2 t, e1, (h.val v (hsub v hv)).1]
    · rw [d2 (!t), e2, (h'.val _ g1).1, g2]

theorem same_record {t : Bool} (hS : C.S.Valid) (hv : ∀ t, (C.A t).valid N B δ)
    (hsame : Same (C.A t) (C.A (!t))) (hm : Starts C s m) (ha : Nice a) (hb : Nice b)
    (h1 : s.follows t a b) (h2 : s.follows (!t) b a) (hc : (C.A t).confined C.S a.path) :
    (C.A (!t)).confined C.S b.path ∧ (C.A t).read C.S a.path = (C.A (!t)).read C.S b.path := by
  obtain ⟨γ, ρ, σ, p⟩ := exists_par ha.1 ha.2.2
  obtain ⟨γ', ρ', σ', p'⟩ := exists_par hb.1 hb.2.2
  have f' := fw hm (!t) (hv _) p' p hb.1 h2
  rw [Bool.not_not] at f'
  rw [p.path] at hc ⊢
  rw [p'.path]
  exact record_eq half_compact (leg (hv t) p ha.1 ha.2.1) (leg (hv (!t)) p' hb.1 hb.2.1)
    (wall_iff (hv t) (hv (!t)) hsame) (excl_iff (hv t) (hv (!t)) hsame) (fw hm t (hv t) p p' ha.1 h1) f' hS hc.2

end IGBlueprint.Lib.Wid.N11_1FinFin

namespace IGBlueprint.Lib.Wid.N11_1FinDefs

open IGBlueprint.Lib.N11_1FinDefs

variable [Tall]

open IGBlueprint
open IGBlueprint.Lib.N11_1FinFin hiding Same Same.symm common_sub core_bij core_closed core_cont
  core_image core_inj core_zero excl_iff excl_imp gate_right left_limit near_common rect_rails
  right_limit same_gate stay_core wall_closed wall_iff wall_imp wall_sub
open IGBlueprint.Lib.Wid.N11_1FinFin

/-- **(4) Agreement of the curves gives the same records.** -/
theorem finish : Finish := by
  intro k δ B n N hk _ C hC s m hs hm J hJ hag
  have hsame : Same (C.A false) (C.A true) := ⟨hC.2.2.1.1, hC.2.2.2.2.1⟩
  have n1 : ∀ᵐ p ∂J, Nice p.1.1 :=
    ae_of_ae_map measurable_fst.aemeasurable (hJ.left.ae_le (ae_nice hk (hs.ready false)))
  have n2 : ∀ᵐ p ∂J, Nice p.2.1 :=
    ae_of_ae_map measurable_snd.aemeasurable (hJ.right.ae_le (ae_nice hk (hs.ready true)))
  filter_upwards [hag, n1, n2] with p hp h1 h2
  have k1 := same_record (t := false) hC.1 hC.2.2.2.1 hsame hm h1 h2 hp.1 hp.2
  have k2 := same_record (t := true) hC.1 hC.2.2.2.1 hsame.symm hm h2 h1 hp.2 hp.1
  exact ⟨⟨fun h => (k1 h).1, fun h => (k2 h).1⟩, fun h => (k1 h).2⟩

end IGBlueprint.Lib.Wid.N11_1FinDefs
