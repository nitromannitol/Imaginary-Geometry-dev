import IGBlueprint.Lib.N11_4ShbStp

/-! # Node 11.4, the middle of a walk, `LawPart`: the law of the arc

`Cx.sum`: the arc is the path of the rule after at most `n + 1` strokes at which it is over. `Cx.law`: the same as an equality of measures. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Shb
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sch IGBlueprint.Lib.N11_4Rdd2
open IGBlueprint.Lib.N11_4Sdm (Pt Mode Env Ref see meas_see Rule Over Stroke strokeLaw)
open IGBlueprint.Lib.N11_4Rdm2 (ana_null)

variable {A : Scheme} {Φ : Strand A} {Dm : ℝ} {G : Set (Curve × Curve)} {w : View → Wall} {φ : View → SphereMap} {r : Rule Ref} {F : Set (Ref × Curve)}
  {S : Env × Curve → Pt} {St : Kernel (Env × Curve) Curve} {v : View} {x y : Curve} {n : ℕ} {B : ℝ}

/-- The paths which are over. -/
def ovS (F : Set (Ref × Curve)) (v : View) : Set Fp := {q | (see (em v q).1, (em v q).2) ∈ F}

theorem meas_ovS (mF : MeasurableSet F) : MeasurableSet (ovS F v) := ((meas_see.comp (meas_em v).fst).prodMk (meas_em v).snd) mF

/-- **The law of the arc**, on sets. -/
theorem Cx.sum [IsFiniteKernel St] (H : Cx Φ Dm G w φ r F S St v x y n B) (K : Env1 Φ x y (w v) (φ v)) (mF : MeasurableSet F) {E : Set Fp} (hE : MeasurableSet E) :
    wlk Φ (w v) (φ v) {c | Φ.Mid y c ∧ (Φ.front c, Φ.arc c) ∈ E} = ∑ j ∈ Finset.range (n + 1 + 1), Lam Φ w φ r St v y j (E ∩ ovS F v) := by
  have := H.fin
  have mE := hE.inter (meas_ovS (v := v) mF)
  have live : ∀ᵐ c ∂wlk Φ (w v) (φ v), ∀ j, Φ.Dep y c → ∀ m, Hist Φ r (v, Φ.front c) j m → Goes Φ c m → (see (v, Φ.front c), m) ∈ r.Lv →
      ∃ z, Live Φ (w v) (φ v) x y (Φ.front c) m z := by
    refine ae_all_iff.2 fun j => ?_
    obtain ⟨T, mT, hT, h0⟩ := H.full j
    have n0 : ∀ᵐ c ∂wlk Φ (w v) (φ v), c ∉ Ps Φ G w φ r v y j (lvS r v \ T) :=
      measure_eq_zero_iff_ae_notMem.1 ((H.ind j _ (meas_lvS.diff mT)).trans h0)
    filter_upwards [H.env, n0] with c hc h1 hd m h2 h3 h4
    have hm : (Φ.front c, m) ∈ T := by
      by_contra h5
      exact h1 ⟨hd, m, ⟨hc hd, h2⟩, h3, h4, h5⟩
    exact ⟨_, H.live (hT _ hm).2.1⟩
  have e1 : wlk Φ (w v) (φ v) {c | Φ.Mid y c ∧ (Φ.front c, Φ.arc c) ∈ E} =
      wlk Φ (w v) (φ v) (⋃ j ∈ Finset.range (n + 1 + 1), Ps Φ G w φ r v y j (E ∩ ovS F v)) := by
    refine measure_congr ?_
    filter_upwards [H.env, H.nice, live] with c hc hN hl
    refine propext ⟨?_, ?_⟩
    · rintro ⟨hM, h1⟩
      obtain ⟨j, hj, h2, h3⟩ := (hN hM.dep).arc H.site K hM fun j m => hl j hM.dep m
      exact mem_iUnion₂.2 ⟨j, Finset.mem_range.2 (Nat.lt_succ_iff.2 hj), hM.dep, _, ⟨hc hM.dep, h2⟩, goes_arc H.site.geo c, h1, h3⟩
    · intro h
      obtain ⟨j, -, hd, m, ⟨-, h2⟩, h3, h4, h5⟩ := mem_iUnion₂.1 h
      obtain ⟨k1, k2⟩ := (hN hd).at_.arc h2 h3 h5
      exact ⟨k1, by rw [k2]; exact h4⟩
  rw [e1, measure_biUnion_finset₀ ?_ fun j _ => ana_null (H.aPs j mE) _]
  · exact Finset.sum_congr rfl fun j _ => H.ind j _ mE
  · intro j _ j' _ hj
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [H.nice] with c hN
    rintro ⟨⟨hd, m, ⟨-, h2⟩, h3, -, h4⟩, -, m', ⟨-, h2'⟩, h3', -, h4'⟩
    exact hj ((hN hd).at_.level h2 h2' h3 h3' h4 h4')

/-- **The law of the arc.** -/
theorem Cx.law [IsFiniteKernel St] (H : Cx Φ Dm G w φ r F S St v x y n B) (K : Env1 Φ x y (w v) (φ v)) (mF : MeasurableSet F)
    (hr : Φ.run x y = wlk Φ (w v) (φ v)) (mF' : MeasurableSet {z : Env × Curve | (see z.1, z.2) ∈ F}) :
    Φ.law₁ x y = Φ.law₀ x y ⊗ₘ ((r.pull see meas_see).tot St (n + 1) mF').comap (Prod.mk v) measurable_prodMk_left := by
  have := H.fin0
  have e0 : Φ.law₀ x y = law0 Φ w φ v y := by unfold Strand.law₀ law0; rw [hr]
  have ma : Measurable fun c => (Φ.front c, Φ.arc c) := (meas_fr H.site).prodMk (N11_4Sdj.meas_arc H.site.geo)
  ext E hE
  have mE := hE.inter (meas_ovS (v := v) mF)
  have e1 : Φ.law₁ x y E = wlk Φ (w v) (φ v) {c | Φ.Mid y c ∧ (Φ.front c, Φ.arc c) ∈ E} := by
    unfold Strand.law₁
    rw [hr, Measure.map_apply ma hE, Measure.restrict_apply (ma hE), inter_comm]; rfl
  rw [e1, H.sum K mF hE, e0, Measure.compProd_apply hE]
  have e2 : ∀ u, ((r.pull see meas_see).tot St (n + 1) mF').comap (Prod.mk v) measurable_prodMk_left u (Prod.mk u ⁻¹' E) =
      ∑ j ∈ Finset.range (n + 1 + 1), Rn r St v j u (Prod.mk u ⁻¹' (E ∩ ovS F v)) := fun u => by
    rw [Kernel.comap_apply, (r.pull see meas_see).tot_apply, Measure.restrict_apply (measurable_prodMk_left hE), Measure.finsetSum_apply]
    rfl
  simp_rw [e2]
  rw [lintegral_finsetSum _ fun j _ => Kernel.measurable_kernel_prodMk_left mE]
  exact Finset.sum_congr rfl fun j _ => Measure.compProd_apply mE

end IGBlueprint.Lib.N11_4Shb
