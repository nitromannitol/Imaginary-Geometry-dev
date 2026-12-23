import IGBlueprint.Lib.N47_2FinPieSlt
import IGBlueprint.Lib.N47_2FinPieDsc
import IGBlueprint.Lib.N47_2FinSli
import IGBlueprint.Lib.N43_2FinCls
import IGBlueprint.Lib.N43_3FinExcLim

/-!
# Node 47.2, `PieceStep`: the curves of the slit field and the rays

`slit_move`: the field of the slit is a translate of the outward field. `rays_known`: the curves read from the outward field are
beginnings of the rays. `exists_lists`: there are seeds and windows for which the curves of the slit field are translates of
beginnings of the rays.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N47_2Fin.Pie

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N47_2Fin
open IGBlueprint.Lib.N43_1Fin (Basis ratW RatIx ChartOk)

variable {K k θ : ℝ} {w : Word} {d : Candidate}

theorem shortHelpers (hk : flowing k) : ShortHelpers k := (N43_2Fin.frozen27_3 k hk).1

theorem planeVersion (hk : flowing k) : ∃ F, PlaneVersion (.flow k 0 0) F := N43_1Fin.version_of N43_2Fin.frozen28_3 hk

/-- **The field of the slit is a translate of the outward field.** -/
theorem slit_move (hK : 0 < K) (he : d.e ∈ frontier half) (h0 : d.e ≠ pt 0) (g : HField) :
    slitField d K g = pullAdd hWin (fun z => z + ((root d : ℝ) : ℂ)) (fun _ => 0) (centeredOut (dual K) g) := by
  unfold slitField root
  by_cases h : d.e = pole
  · rw [ite_eq_left h, ite_eq_left h]; rfl
  · rw [ite_eq_right h, ite_eq_right h, out_target hK (value_ne_zero he h0 h), ← moveField_eq]
    show pullAdd hWin (fun z => z + (d.x : ℂ)) (fun _ => 0) (pullAdd hWin (fun z => z + ((-(value d.e).re⁻¹ : ℝ) : ℂ)) (fun _ => 0) _) = _
    rw [(N42_1Fin.conf_shift _).pullAdd_comp (N42_1Fin.conf_shift _) continuousOn_const continuousOn_const]
    refine N42_1Fin.pullAdd_congr (fun z _ => ?_) (fun z _ => add_zero _) _
    show z + (d.x : ℂ) + ((-(value d.e).re⁻¹ : ℝ) : ℂ) = z + ((d.x - (value d.e).re⁻¹ : ℝ) : ℂ)
    push_cast; ring

/-- The outward field has the law of its boundary data. -/
theorem out_law (K : ℝ) (w : Word) :
    AEMeasurable (centeredOut (dual K)) (w.field K) ∧ (w.field K).map (centeredOut (dual K)) = (w.outerSteps K).law := by
  have hP := N7_1F.isProb_word K w
  have h1 := out_gff K w
  rw [outS_eq] at h1
  exact ⟨h1.1.aemeasurable, law_of_gff (outerSteps_valid _ _) h1⟩

/-- **The curves of the field are beginnings of the rays**, which stay in the closed half-plane. -/
theorem rays_known (hk : flowing k) {b : Steps} (hb : b.valid) {z : ℕ → ℂ} (hz : denseList hWin z) (θ : ℝ) :
    ∀ᵐ h ∂b.law, (∀ p : Ix z (ratW (points hWin)), ∃ m,
      (cds k θ z (ratW (points hWin)) h p).Prefix (Ray.geometry hWin (z p.1.1) (halfRay k θ b (z p.1.1) h) m)) ∧
      ∀ j n, (Ray.geometry hWin (z j) (halfRay k θ b (z j) h) n).trace ⊆ closure half := by
  have hgood := N26_1Fin.flow_good k hk
  have hw := N43_1Fin.ratW_basis (points hWin)
  have hzH : ∀ j, z j ∈ H := fun j => hz.1 ⟨j, rfl⟩
  have hv : ∀ j, HalfVersion k θ b (z j) (halfRay k θ b (z j)) := fun j => N43_2Fin.version hk hb (hzH j)
  have h1 : ∀ᵐ h ∂b.law, ∀ p : Ix z (ratW (points hWin)), ∃ m,
      (cds k θ z (ratW (points hWin)) h p).Prefix (Ray.geometry hWin (z p.1.1) (halfRay k θ b (z p.1.1) h) m) := by
    refine ae_all_iff.2 fun p => ?_
    have hp := hw.pair p.1.2
    filter_upwards [N43_1Fin.code_sample hgood (planeVersion hk) (N43_1Fin.half_fits hb) (hv p.1.1).2 p.2 hp.c1 hp.c2 hp.ins (hp.inside subset_rfl),
      N43_1Fin.ae_rg_one hgood (N43_1Fin.half_fits hb) (hv p.1.1).2] with x h1 h2 using h1.geometry h2
  have h2 : ∀ᵐ h ∂b.law, ∀ j n, (Ray.geometry hWin (z j) (halfRay k θ b (z j) h) n).trace ⊆ closure half := by
    refine ae_all_iff.2 fun j => ?_
    filter_upwards [N43_3Fin.land k θ b (z j) hk hb (hzH j), N43_2Fin.ae_fine_half (θ := θ) hk hb (hzH j)] with h ⟨q, hq, h1⟩ h2
    exact (N43_2Fin.closeStep (z j) _ q (hzH j) h2 hq h1).2.2.2
  filter_upwards [h1, h2] with h e1 e2 using ⟨e1, e2⟩

/-- **The lists for the slit.** -/
theorem exists_lists (hK : 4 < K) (hw : w.branching K) (hd : d.valid K w) {z : ℕ → ℂ} (hz : denseList hWin z) (θ : ℝ) :
    ∃ (ι : Type) (_ : Countable ι) (q : ℕ → ℂ) (v : ι → Window × Window), denseList hWin q ∧ Basis (points hWin) v ∧
      ∀ᵐ g ∂w.field K, ∀ p : Ix q v, (cds (dual K) θ q v (slitField d K g) p).trace ⊆ half ∧ ∃ j : ℕ × ℕ,
        ((cds (dual K) θ q v (slitField d K g) p).map (translate ((root d : ℝ) : ℂ))).Prefix
          (Ray.geometry hWin (z j.1) (halfRay (dual K) θ (w.outerSteps K) (z j.1) (centeredOut (dual K) g)) j.2) := by
  have hk := dual_flowing hK
  set f := translate ((root d : ℝ) : ℂ) with hf
  have hc : N42_1Fin.Conf (localCoord f) := N42_1Fin.conf_shift (root d)
  have hl : Lift H (localCoord f) fun _ => 0 := lift_add _
  obtain ⟨hV', C⟩ := N43_1Fin.conf_of N43_1Fin.half_sc hc.hol hc.inj hl.1 hl.2
  set V := N43_1Fin.imW (localCoord f) hWin with hVd
  have hV : V ≤ hWin := by
    show points V ⊆ points hWin
    rw [hV']; rintro _ ⟨z, hz, rfl⟩; exact hc.maps hz
  obtain ⟨hHG, hHt, hHc, -⟩ := N43_1Fin.half_greenian
  have hne : (points V).Nonempty := by
    obtain ⟨x, hx⟩ := hHG.1
    exact ⟨_, C.bij.mapsTo hx⟩
  obtain ⟨en, hen⟩ := N43_1Fin.exists_enum_dense hz hV hne
  have hw' := N43_1Fin.ratW_basis (points hWin)
  refine ⟨_, inferInstance, _, _, C.pull_dense hz hV hen, C.pull_basis hw' hV, ?_⟩
  have hbv : ((d.profile K w).moved d.x).valid := moved_valid (profile_valid d K w) _
  have f1 := N43_1Fin.ae_chart hk (planeVersion hk) C hHG hHt hHc le_rfl (N25_6Fin.mean_spec hbv).1 θ hw' hV (q := z) (e := en)
  have f2 := slit_ae hK hw hd f1
  have f3 := rays_known hk (outerSteps_valid K w) hz θ
  obtain ⟨o1, o2⟩ := out_law K w
  rw [← o2] at f3
  filter_upwards [f2, ae_of_ae_map o1 f3] with g g1 g2 p
  have hs := slit_move (by linarith : 0 < K) hd.1 hd.2.1 g
  have hch : ChartOk (dual K) (θ * (Seed.flow (dual K) 0 0).σ) hWin V (localCoord f) _ z en (ratW (points hWin)) (slitField d K g)
      (centeredOut (dual K) g) :=
    g1 hWin (centeredOut (dual K) g) hV fun O' _ hO' => by
      have hO'' : O' ≤ hWin := subset_closure.trans hO'
      rw [hs, ← N27_3Fin.pullAdd_self hO'']
      have q4 := N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) (W := O') (f := localCoord f)
        (g := fun v => v) (a := fun _ => 0) (b := fun _ => 0) C.fd C.bij.injOn
        (fun v hv => hV (C.bij.mapsTo hv)) continuousOn_const differentiableOn_id (injOn_id _)
        (fun v hv => hO'' hv) continuousOn_const (centeredOut (dual K) g)
      exact q4.trans (N14_1.pullAdd_congrOn (fun v _ => rfl) (fun v _ => by simp) _)
  obtain ⟨h1, p', h2⟩ := cds_chart (fun _ _ => rfl) C hw' hV hen hch p
  obtain ⟨m, hm⟩ := g2.1 p'
  exact ⟨h1, (p'.1.1, m), h2 ▸ hm⟩

end IGBlueprint.Lib.N47_2Fin.Pie
