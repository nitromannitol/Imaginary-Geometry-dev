import IGBlueprint.Lib.N40_4FinGpc
import IGBlueprint.Lib.N40_4FinCrz
import IGBlueprint.Lib.N40_4FinGrs
import IGBlueprint.Lib.N42_4FinCdx
import IGBlueprint.Lib.N48_4FinSel

/-!
# Node 40.4: the cell of the plane which the own state sees

`Wl p d a b`: the walls are the sampled rays of two fine rays. `gap_cell`: the chart of the gap, composed with the zipping map of the
own state, is a cell of the plane without the walls and without the past of the ray.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N40_2Rep
open IGBlueprint.Lib.N29_7Fin (Fine LiftOK)
open IGBlueprint.Lib.N29_5Fin (Gap)
open IGBlueprint.Lib.N42_1Fin (Conf)

variable {p : Seed} {K : ℝ} {u v : StrictPlan} {d : Walls} {a b a' b' : PlaneRay} {l : Lens} {h : PlaneField} {q : ℝ}

/-- The walls are the sampled rays of two fine rays. -/
structure Wl (d : Walls) (a b : PlaneRay) : Prop where
  walls : d = (a.sequence, b.sequence)
  fa : Fine a
  fb : Fine b
  ta : Thr a
  tb : Thr b

theorem ae_thr_origin (hp : p.sector K) (θ : ℝ) : ∀ᵐ h ∂wpField p.r, Thr (originRay p θ h.rep) := by
  have hpg := hp.2.2.1
  have hq := sector_q_lt hp
  have hr := N21_2.seed_r_pos hpg
  have hF := planeVersion_spec hpg hq
  have h0 : ∀ᵐ y ∂wpField p.r, Thr (planeVersion p y) := by
    have h : ∀ᵐ x ∂entrance p, Thr x.1 := (N28_4Fin.ae_nice hpg hq).mono fun x hx => thr_of_nice hx
    rw [N29_2Closed.entrance_eq_map hpg hF] at h
    exact ae_of_ae_map (hF.1.prodMk measurable_id).aemeasurable h
  rw [← N29_1.wpField_map_raise hpg (θ * p.σ)] at h0
  exact (ae_of_ae_map (N29_1.measurable_modField_raise hr (θ * p.σ)).aemeasurable h0).mono fun h h1 => thr_add h1 _

theorem wl_ae (hp : p.sector K) : ∀ᵐ x ∂wpField p.r, ∃ a b, Wl (walls p x) a b := by
  filter_upwards [ae_origin_line hp (π/2), ae_origin_line hp (3*π/2), ae_thr_origin hp (π/2), ae_thr_origin hp (3*π/2)] with x a1 a2 a3 a4
  obtain ⟨m, hm⟩ := sector_shift p x
  refine ⟨_, _, rfl, ?_, ?_, ?_, ?_⟩
  · rw [hm]; show Fine (originRay p (π/2) _); rw [(a1.2 m).1]; exact a1.1.addIndex m
  · rw [hm]; show Fine (originRay p (3*π/2) _); rw [(a2.2 m).1]; exact a2.1.addIndex m
  · rw [hm]; show Thr (originRay p (π/2) _); rw [(a1.2 m).1]; exact thr_add a3 m
  · rw [hm]; show Thr (originRay p (3*π/2) _); rw [(a2.2 m).1]; exact thr_add a4 m

theorem Wl.pos (W : Wl d a b) (p : Seed) : (wallLines p d).1.pos = a.tipLog ∧ (wallLines p d).2.pos = b.tipLog := by
  rw [W.walls]; exact ⟨N29_7Fin.sheet_zero W.fa p _, N29_7Fin.sheet_zero W.fb p _⟩

theorem Wl.lineP (W : Wl d a b) (p : Seed) : LineP (wallLines p d).1 := by
  rw [W.walls]; exact lineP_sheet W.fa p _

/-- The plane without the walls. -/
def offW (d : Walls) (p : Seed) : Set ℂ := offTwo (wallLines p d).1.pos (wallLines p d).2.pos

theorem Wl.off (W : Wl d a b) (p : Seed) : offW d p = (insert 0 (range a.η) ∪ insert 0 (range b.η))ᶜ := by
  have e : ∀ {e : PlaneRay}, Fine e → Complex.exp '' range e.tipLog = range e.η := fun he => by
    rw [← range_comp]; exact congrArg range (funext fun t => he.exp t)
  unfold offW offTwo
  rw [(W.pos p).1, (W.pos p).2, image_union, e W.fa, e W.fb]
  congr 1
  ext z; simp only [mem_insert_iff, mem_union]; tauto

theorem Ofd.eq (O : Ofd u p q d h a' b') (W : Wl d a b) : IsClosed (offW d p)ᶜ ∧ offH u p d q h = offW d p \ (run u p h).e.trace q := by
  have e : ∀ {e e' : PlaneRay}, Thr e → Thr e' → e.sequence = e'.sequence → range e.η = range e'.η := fun h1 h2 h3 => by
    rw [← range_pieces h1, ← range_pieces h2, h3]
  have h1 := O.walls.symm.trans W.walls
  have e1 := e O.ha W.ta (congrArg Prod.fst h1)
  have e2 := e O.hb W.tb (congrArg Prod.snd h1)
  rw [W.off p, compl_compl, ← e1, ← e2]
  refine ⟨O.ca.union O.cb, ?_⟩
  rw [O.off, off3, compl_union]; rfl

/-- **The cell of the own state.** -/
theorem gap_cell (B : Btw v p d h) (hl : l.occupied p d) (hW : IsClosed (offW d p)ᶜ) {G : ℂ → ℂ} {A : ℂ → ℝ} (hG : Conf G)
    (hA : IGBlueprint.Lift H G fun z => -A z) {P : Set Sph} (hF : Fro G P) {E : Set ℂ} (hE : IsClosed E)
    (hP : ∀ w ∈ H, pt w ∈ P → Complex.exp (l.liftMap w) ∈ E) (hd : ∀ z ∈ H, Complex.exp (l.liftMap (G z)) ∉ E) :
    Cell (offW d p \ E) (fun z => l.liftMap (G z)) fun z => l.argument (G z) - A z := by
  have O := lens_ok B hl
  have hH : H ⊆ closure H \ {0} := fun z hz => ⟨subset_closure hz, fun e => by
    rw [mem_singleton_iff.1 e] at hz; exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from hz)⟩
  have hsub : points l.dom ⊆ (wallLines p d).1.gapRegion (wallLines p d).2 := by
    obtain ⟨z, -, hU⟩ := hl.1.2.1; rw [hU]; exact connectedComponentIn_subset _ _
  have hi : InjOn (fun z => Complex.exp (l.liftMap z)) H := fun x hx y hy e =>
    O.inj (hH hx) (hH hy) (B.inj (hsub (O.maps hx)) (hsub (O.maps hy)) e)
  have hdf : DifferentiableOn ℂ (fun z => Complex.exp (l.liftMap z)) H := Complex.differentiable_exp.comp_differentiableOn O.diff
  have him : (fun z => Complex.exp (l.liftMap z)) '' H = Complex.exp '' points l.dom := by
    rw [show (fun z => Complex.exp (l.liftMap z)) = Complex.exp ∘ l.liftMap from rfl, image_comp]
    exact congrArg _ (O.maps.image_subset.antisymm O.surj)
  have hoW : IsOpen (offW d p) := isClosed_compl_iff.1 hW
  have hC : IsComp (offW d p) (Complex.exp '' points l.dom) := gap_comp B.ha B.hc hl.1.2.1 hoW fun t =>
    wall_dom B.ha B.hb B.hc B.h1 B.h2 B.fr B.inj hl.1 t
  have hoV : IsOpen (G '' H) := open_im hG.hol hG.inj oH subset_rfl
  have hVH : G '' H ⊆ H := image_subset_iff.2 hG.maps
  have hpr : pr (fun z => l.liftMap (G z)) '' H = (fun z => Complex.exp (l.liftMap z)) '' (G '' H) := by rw [image_image]; rfl
  have hSo : IsOpen (offW d p \ E) := hoW.sdiff hE
  refine ⟨O.diff.comp hG.hol hG.maps, ?_, ?_, hSo, ?_⟩
  · have := N6_4Fin.lift_comp oH O.diff hG.hol hG.maps (N42_4Fin.lens_arg2 hl.1.1) hA
    exact this
  · exact fun x hx y hy e => hG.inj hx hy (hi (hG.maps hx) (hG.maps hy) e)
  · rw [hpr]
    refine N48_4Fin.isComp_of (open_im hdf hi hoV hVH) ?_ ?_ (disjoint_left.2 fun w hw hw' => ?_)
    · refine IsConnected.image ?_ _ (hdf.continuousOn.mono hVH)
      exact ((convex_halfSpace_im_gt (0 : ℝ)).isConnected ⟨Complex.I, by simp⟩ : IsConnected H).image _ hG.hol.continuousOn
    · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      refine ⟨?_, hd z hz⟩
      obtain ⟨y, -, hU⟩ := hC
      have : Complex.exp (l.liftMap (G z)) ∈ Complex.exp '' points l.dom := mem_image_of_mem _ (O.maps (hG.maps hz))
      rw [hU] at this; exact connectedComponentIn_subset _ _ this
    · rcases front_comp hdf hi hoV hVH hw with h1 | ⟨y, hy, h1, rfl⟩
      · rw [him] at h1
        have := N48_4Fin.frontier_comp (A := (offW d p)ᶜ) hW (by rwa [compl_compl]) h1
        exact this hw'.1
      · exact hw'.2 (hP y hy (hF y hy h1))

end IGBlueprint.Lib.N40_4Fin
