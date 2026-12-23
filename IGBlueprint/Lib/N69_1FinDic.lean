import IGBlueprint.Lib.N69_1FinChn
import IGBlueprint.Lib.N47_4FinVDsy
import IGBlueprint.Lib.N47_4FinVSim

/-!
# Node 69.1: the first hits of the balls inside the image of a gap

`hit_gap`: the first hits of the rational balls inside `F '' half` are dense in the time of every strand. `dicG`: the dictionary of these tests; it is dense
(`dicG_dense`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N30_2Rec
open IGBlueprint.Lib.N47_3Fin (planOf hitTurn robT logG robT_eq mv mv_run eta_im mem_cl)
open IGBlueprint.Lib.N47_4Fin (dic dic_valid nm nm_surj angs PL prg s0 sim_run list_ds evr pl_last ball_off firstHit_spec)
open IGBlueprint.Lib.N40_1Fin (ds al_iff)
open IGBlueprint.Lib.N42_3Fin (hK_dual)

variable {K k : ℝ} {b : Steps} {D : HitBook} {F f : SphereMap} {p : Curve} {G : HField}

/-- The map of a gap does not identify an inner point with a boundary point of the chart. -/
theorem off_bd (hF : Chart F) (hf : Geo f p) {x : ℝ} {z : Sph} (hz : z ∈ half) : F (f (realPt x)) ≠ F (f z) := by
  intro h
  obtain ⟨h1, h2⟩ := hf.up hz
  by_cases h3 : f (realPt x) ∈ half
  · have h4 := hF.inj h3 h1 h
    rcases eq_or_ne x 0 with rfl | hx
    · rw [N7_3Fin.realPt_zero, hf.tip] at h4
      exact h2 (h4 ▸ N7_3Fin.finish_mem _)
    · obtain ⟨s, hs⟩ := N42_1Fin.exists_side hx
      rcases hf.bd s x hs with h5 | ⟨y, -, h5⟩
      · exact h2 (h4 ▸ h5)
      · exact N7_3Fin.realPt_not_half y (h5 ▸ h3)
  · exact hF.off _ ⟨hf.maps (N6_4Fin.realPt_mem x), h3⟩ (h ▸ mem_image_of_mem _ h1)

/-- **The first hits of the balls inside the image are dense in the time of a strand.** -/
theorem hit_gap (hF : Chart F) (hf : Geo f p) {w : Word} {a : Stage} (ha : Reg w a) {u v : ℝ≥0∞} (huv : u < v) (hv : v ≤ a.life) :
    ∃ q : ℚ × ℚ × ℚ, pt '' D.tests (.inl q) ⊆ F '' half \ {pt 0} ∧ ∃ s : ℝ≥0,
      HitProgram.firstHit (pt '' D.tests (.inl q)) (fun t => F (f (pt (a.η t)))) = s ∧ (s : ℝ≥0∞) ∈ Ioo u v ∧ a.η s ∈ IGBlueprint.H := by
  obtain ⟨r₁, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 huv
  obtain ⟨r₂, h3, h4⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h2
  obtain ⟨t₀, ht, hH, hz⟩ : ∃ t₀ ∈ Ioo r₁ r₂, a.η t₀ ∈ IGBlueprint.H ∧ F (f (pt (a.η t₀))) ≠ pt 0 := by
    obtain ⟨t₀, ht, hH⟩ := N42_4Fin.strand_int ha (ENNReal.coe_lt_coe.1 h3) (h4.le.trans hv)
    by_cases hz : F (f (pt (a.η t₀))) = pt 0
    · have h5 : (t₀ : ℝ≥0∞) ≤ a.life := (ENNReal.coe_le_coe.2 ht.2.le).trans (h4.le.trans hv)
      obtain ⟨t₂, ht2, hH2⟩ := N42_4Fin.strand_int ha ht.1 h5
      refine ⟨t₂, ⟨ht2.1, ht2.2.trans ht.2⟩, hH2, fun h => ht2.2.ne (ha.inj ((ENNReal.coe_le_coe.2 ht2.2.le).trans h5) h5 ?_)⟩
      have i1 : pt (a.η t₂) ∈ half := ⟨_, hH2, rfl⟩
      have i2 : pt (a.η t₀) ∈ half := ⟨_, hH, rfl⟩
      exact OnePoint.coe_injective (hf.inj i1 i2 (hF.inj (hf.up i1).1 (hf.up i2).1 (h.trans hz.symm)))
    · exact ⟨t₀, ht, hH, hz⟩
  have hη := ha.cont
  have hX : Continuous fun t => F (f (pt (a.η t))) :=
    (hF.cont.comp hf.cont hf.maps).comp_continuous (OnePoint.continuous_coe.comp hη) fun t => mem_cl (eta_im ha t)
  obtain ⟨t₁, ht1, hin⟩ : ∃ t₁ ∈ Ico r₁ t₀, ∀ t ∈ Ioc t₁ t₀, a.η t ∈ IGBlueprint.H := by
    have hO : {t | a.η t ∈ IGBlueprint.H} ∈ 𝓝 t₀ := (QuantumZipper.isOpen_H.preimage hη).mem_nhds hH
    obtain ⟨m, hm, hm'⟩ := exists_Ioc_subset_of_mem_nhds hO ⟨r₁, ht.1⟩
    exact ⟨max m r₁, ⟨le_max_right _ _, max_lt hm ht.1⟩, fun t h5 => hm' ⟨(le_max_left _ _).trans_lt h5.1, h5.2⟩⟩
  have hlt : ∀ t ≤ t₀, (t : ℝ≥0∞) ≤ a.life := fun t h5 => (ENNReal.coe_le_coe.2 (h5.trans ht.2.le)).trans (h4.le.trans hv)
  have hh : pt (a.η t₀) ∈ half := ⟨_, hH, rfl⟩
  have hg := (hf.up hh).1
  obtain ⟨x, hx, hx'⟩ := hF.maps hg
  set C := (fun t => F (f (pt (a.η t)))) '' Icc 0 t₁ ∪ (F '' half \ {pt 0})ᶜ with hC
  have hCc : IsClosed C := (isCompact_Icc.image hX).isClosed.union (hF.opn.sdiff isClosed_singleton).isClosed_compl
  have hxC : pt x ∉ C := by
    rintro (⟨t, h5, h6⟩ | h6)
    · simp only at h6
      rw [hx'] at h6
      by_cases h7 : a.η t ∈ IGBlueprint.H
      · have h8 : pt (a.η t) ∈ half := ⟨_, h7, rfl⟩
        have h9 := OnePoint.coe_injective (hf.inj h8 hh (hF.inj (hf.up h8).1 hg h6))
        exact absurd (ha.inj (hlt t (h5.2.trans ht1.2.le)) (hlt t₀ le_rfl) h9) (h5.2.trans_lt ht1.2).ne
      · have h8 : (a.η t).im = 0 := le_antisymm (not_lt.1 h7) (eta_im ha t)
        have h9 : a.η t = (((a.η t).re : ℝ) : ℂ) := Complex.ext rfl (by rw [h8, Complex.ofReal_im])
        rw [h9] at h6
        exact off_bd hF hf hh h6
    · exact h6 ⟨⟨_, hg, hx'.symm⟩, fun h7 => hz (hx'.symm.trans h7)⟩
  obtain ⟨q, hq1, hq2⟩ := ball_off D (by simpa [IGBlueprint.D] using hx) hCc hxC
  obtain ⟨s, h5, h6, h7, h8⟩ := firstHit_spec (X := fun t => F (f (pt (a.η t))))
    (N47_4Fin.isClosed_test D (.inl q)) hX (t₀ := t₀) (by rw [← hx']; exact hq1)
  have h9 : t₁ < s := by
    by_contra hle
    exact disjoint_left.1 hq2 (Or.inl ⟨s, ⟨bot_le, not_lt.1 hle⟩, rfl⟩) h6
  refine ⟨q, fun y hy => ?_, s, h7, ⟨h1.trans_le (ENNReal.coe_le_coe.2 (ht1.1.trans h9.le)), (ENNReal.coe_le_coe.2 (h5.trans ht.2.le)).trans_lt h4⟩, hin s ⟨h9, h5⟩⟩
  by_contra h10
  exact disjoint_left.1 hq2 (Or.inr h10) hy

/-! ### The dictionary -/

/-- The names of the tests inside the image. -/
def ins (D : HitBook) (F : SphereMap) : Set ℕ := {n | pt '' D.tests (nm n) ⊆ F '' half \ {pt 0}}

theorem ins_ne (D : HitBook) (F : SphereMap) : (ins D F).Nonempty := by
  obtain ⟨n, hn⟩ := nm_surj (.inl (0, 0, 0))
  refine ⟨n, ?_⟩
  show pt '' D.tests (nm n) ⊆ _
  rw [hn, show D.tests (.inl (0, 0, 0)) = ∅ by simp [HitBook.tests], image_empty]
  exact empty_subset _

theorem exists_enum (D : HitBook) (F : SphereMap) : ∃ σ : ℕ → ℕ, ins D F = range σ := (Set.to_countable _).exists_eq_range (ins_ne D F)

/-- An enumeration of these names. -/
def en (D : HitBook) (F : SphereMap) : ℕ → ℕ := (exists_enum D F).choose

theorem en_range (D : HitBook) (F : SphereMap) : ins D F = range (en D F) := (exists_enum D F).choose_spec

/-- **The dictionary of the first hits inside the image.** -/
def dicG (D : HitBook) (F : SphereMap) : ChordDictionary := fun θ n => dic [] F D θ (en D F n)

theorem dicG_valid (hF : ContinuousOn F half) : (dicG D F).valid angs := fun θ _ n => dic_valid hF [] D θ (en D F n)

/-- The letters in the large dictionary. -/
def enl (D : HitBook) (F : SphereMap) (l : List (angs × ℕ)) : List (angs × ℕ) := l.map fun i => (i.1, en D F i.2)

theorem ds_enl (l : List (angs × ℕ)) : ds (dicG D F) l = ds (dic [] F D) (enl D F l) := by
  unfold enl ds
  rw [List.map_map]; rfl

theorem dicG_dense (hF : Chart F) (hP : ∀ (l : List (angs × ℕ)) (ψ : angs), Path k b (PL l ψ D F []) G) : (dicG D F).dense (s0 k b G) k angs := by
  intro p hp hav θ hθ hr u v huv hv
  obtain ⟨l₀, rfl⟩ := list_ds hp
  rw [ds_enl] at hav hr hv ⊢
  set l := enl D F l₀
  obtain ⟨h1, h2⟩ := sim_run (ψ := ⟨θ, hθ⟩) (al_iff.2 hav) le_rfl
  rw [List.take_length] at h1 h2
  have hPl := hP l ⟨θ, hθ⟩
  set c := (s0 k b G).run k (ds (dic [] F D) l) with hc
  have hst := hPl.st l.length
  have hla := hPl.launch l.length _ (by rw [h1]; exact pl_last) (by rw [h1]; exact hr)
  have hmv := mv_run hPl l.length (by rw [h1]; exact h2)
  rw [h1] at hst hla hmv
  have hgeo : Geo c.chart c.past := (hst.live h2).1.geo
  have hreg : Reg (c.turn k θ) (c.strand k θ) := hla.ok.reg
  have hG : ∀ z, logG F ([] ++ c.record.map evr) z = (F ∘ c.chart) (pt z) := fun z => congrArg F (hmv z)
  obtain ⟨q, hq, s, a1, a2, a3⟩ := hit_gap (D := D) hF hgeo hreg huv hv
  obtain ⟨n₀, hn₀⟩ := nm_surj (.inl q)
  obtain ⟨n, hn⟩ : n₀ ∈ range (en D F) := by rw [← en_range]; show pt '' D.tests (nm n₀) ⊆ _; rw [hn₀]; exact hq
  have e : dicG D F θ n c.record (c.strand k θ) = s := by
    unfold dicG dic
    rw [hn, hn₀, ← a1]
    exact robT_eq (Γ := fun z => (F ∘ c.chart) (pt z)) (N47_4Fin.isClosed_test D (.inl q))
      ((hF.cont.comp hgeo.cont hgeo.maps).comp OnePoint.continuous_coe.continuousOn fun z hz => mem_cl hz) hG hreg.cont fun t => eta_im hreg t
  refine ⟨n, by rw [e]; exact a2, hr, ?_, ?_, ?_⟩
  · show 0 < dicG D F θ n c.record (c.strand k θ)
    rw [e]; exact bot_le.trans_lt a2.1
  · show dicG D F θ n c.record (c.strand k θ) < _
    rw [e]; exact a2.2.trans_le hv
  · show (c.strand k θ).η (dicG D F θ n c.record (c.strand k θ)).toNNReal ∈ _
    rw [e]; exact a3

end IGBlueprint.Lib.N69_1Fin
