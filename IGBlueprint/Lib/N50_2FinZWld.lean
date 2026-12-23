import IGBlueprint.Lib.N50_2FinZInv
import IGBlueprint.Lib.N32_1FinIdx
import IGBlueprint.Lib.N32_1FinBr
import IGBlueprint.Lib.N32_1FinChart

/-!
# Node 50.2, step `LastStep`: the world with the point `p`

`exists_world`: if `p` is on no ray of a world, then there are rays from `p` such that `S ∪ {p}` is a world too. No probability.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N50_2Fin.LastZ

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin (Mat pos Nice Germ CR)
open IGBlueprint.Lib.N29_11Fin (line prj prj_line properLine)
open IGBlueprint.Lib.N31_1Fin (Joined)
open IGBlueprint.Lib.N31_2Fin (Nets dy)
open IGBlueprint.Lib.N32_1Fin

variable {k : ℝ} {p : ℂ} {S : Set ℂ} {𝒱 : Ultrafilter ℂ} {e e' : ℂ → PlaneRay} {x y : PlaneRay} {A B : ℝ → ℂ}

theorem World.two (W : World k e e' S) {w : ℂ} (hw : w ∈ S) : Two2 (e w) (e' w) where
  nice := W.nL w hw
  nice' := W.nR w hw
  alt := W.alt w hw
  sep := fun i j s t hst => World.noRun (World.sw W) hw hw _ (properLine (W.nL w hw) i).cont (prj_line (W.nL w hw) i w) j s t hst
  sep' := fun i j s t hst => World.noRun W hw hw _ (properLine (W.nR w hw) i).cont (prj_line (W.nR w hw) i w) j s t hst

/-- The path from `p` of one family. -/
theorem exists_nb (hN : Nets (pth e)) (hn : ∀ w ∈ dy, Nice (e w)) (hp : ∀ w ∈ dy, ∀ t, pth e w t ≠ p) (h𝒱 : (𝒱 : Filter ℂ) ≤ 𝓝 p)
    (hd : ∀ᶠ w in (𝒱 : Filter ℂ), w ∈ dy) :
    ∃ A, Nb 𝒱 e p A ∧ ∀ r : ℝ, ∃ w ∈ dy, ∃ s ≤ r, ∃ t, Mat A (pth e w) s t := by
  have hb : ∀ w ∈ dy, Tendsto (pth e w) atBot (𝓝 w) := fun w hw => by
    have := (N22_1Fin.Starts.tendsto (hn w hw).full.st).add_const w
    rwa [zero_add] at this
  have ht : ∀ w ∈ dy, Tendsto (pth e w) atTop (Bornology.cobounded ℂ) := fun w hw => by
    rw [← tendsto_norm_atTop_iff_cobounded]
    have h2 := tendsto_atTop_add_const_right _ (-‖w‖) (tendsto_norm_cobounded_atTop.comp (hn w hw).top)
    refine tendsto_atTop_mono (fun t => ?_) h2
    have := norm_sub_le ((e w).η t + w) w
    rw [add_sub_cancel_right] at this
    show ‖(e w).η t‖ + -‖w‖ ≤ ‖(e w).η t + w‖; linarith
  obtain ⟨A, a1, a2, a3, a4⟩ := exists_limit (x := pth e) (fun w hw => (hn w hw).cont.add continuous_const) hb ht hN 𝒱 h𝒱 hd
  refine ⟨A, ⟨a1, a2, ?_, fun t => ?_, h𝒱, hd.mono hn, a3⟩, a4⟩
  · obtain ⟨w, hw, s, -, t, φ, hφ⟩ := a4 0
    rw [← tendsto_norm_atTop_iff_cobounded]
    refine tendsto_atTop_atTop.2 fun M => ?_
    obtain ⟨b, hb⟩ := tendsto_atTop_atTop.1 (tendsto_norm_cobounded_atTop.comp (ht w hw)) M
    refine ⟨φ.symm ⟨max b t, mem_Ici.2 (le_max_right _ _)⟩, fun r hr => ?_⟩
    have h1 : (φ.symm ⟨max b t, mem_Ici.2 (le_max_right _ _)⟩ : Ici s) ≤ ⟨r, (φ.symm ⟨max b t, mem_Ici.2 (le_max_right _ _)⟩).2.trans hr⟩ := hr
    have h2 := φ.monotone h1
    rw [φ.apply_symm_apply] at h2
    rw [← hφ ⟨r, (φ.symm ⟨max b t, mem_Ici.2 (le_max_right _ _)⟩).2.trans hr⟩]
    exact hb _ ((le_max_left _ _).trans h2)
  · obtain ⟨w, hw, s, hs, t', φ, hφ⟩ := a4 t
    rw [← hφ ⟨t, hs⟩]; exact hp w hw _

/-- The germs of the path from `p` are germs of rays of the world. -/
def Lkd (e : ℂ → PlaneRay) (S : Set ℂ) (x : ℝ → ℂ) : Prop :=
  ∀ r₀ : ℝ, ∃ w ∈ S, ∃ s < r₀, ∃ t, Mat x (pth e w) s t

theorem Lkd.germ (h : Lkd e S A) (r : ℝ) : ∃ w ∈ S, ∃ r', Germ A (pth e w) r r' := by
  obtain ⟨w, hw, s, hs, t, m⟩ := h r
  obtain ⟨τ, -, hτ⟩ := germ_of_mat m
  exact ⟨w, hw, τ r, hτ r hs⟩

theorem lkd_self {u : ℂ} (hu : u ∈ S) : Lkd e S (pth e u) := fun r₀ => ⟨u, hu, r₀ - 1, by linarith, r₀ - 1, ⟨OrderIso.refl _, fun _ => rfl⟩⟩

/-- **The world with the point `p`.** -/
theorem world_insert (W : World k e e' S) (hx : Nice x) (hy : Nice y) (ha : ∃ d, N29_11Fin.Alt x y d) (hp : p ∉ S)
    (off : ∀ v ∈ S, ∀ t, pth e v t ≠ p) (off' : ∀ v ∈ S, ∀ t, pth e' v t ≠ p) (lx : Lkd e S (pos x p)) (ly : Lkd e' S (pos y p)) :
    World k (Function.update e p x) (Function.update e' p y) (insert p S) := by
  classical
  set E := Function.update e p x with hE
  set E' := Function.update e' p y with hE'
  have ne : ∀ u ∈ S, u ≠ p := fun u hu h => hp (h ▸ hu)
  have eS : ∀ u ∈ S, E u = e u := fun u hu => Function.update_of_ne (ne u hu) _ _
  have eS' : ∀ u ∈ S, E' u = e' u := fun u hu => Function.update_of_ne (ne u hu) _ _
  have eP : E p = x := Function.update_self _ _ _
  have eP' : E' p = y := Function.update_self _ _ _
  have qS : ∀ u ∈ S, pth E u = pth e u := fun u hu => by unfold pth; rw [eS u hu]
  have qS' : ∀ u ∈ S, pth E' u = pth e' u := fun u hu => by unfold pth; rw [eS' u hu]
  have qP : pth E p = pos x p := by unfold pth; rw [eP]
  have qP' : pth E' p = pos y p := by unfold pth; rw [eP']
  have L : ∀ u ∈ insert p S, Lkd e S (pth E u) := by
    rintro u (rfl | hu)
    · rw [qP]; exact lx
    · rw [qS u hu]; exact lkd_self hu
  have L' : ∀ u ∈ insert p S, Lkd e' S (pth E' u) := by
    rintro u (rfl | hu)
    · rw [qP']; exact ly
    · rw [qS' u hu]; exact lkd_self hu
  have hne : ∀ {f : ℂ → PlaneRay} {v : ℂ}, Nice (f v) → ∀ t, pth f v t ≠ v := fun {f v} h t h1 =>
    (N29_11Fin.logProps h).ne t (by have : (f v).η t + v = v := h1; simpa using this)
  have mm : ∀ {f : ℂ → PlaneRay} {a b : ℝ → ℂ}, (∀ u ∈ S, ∀ v ∈ S, ∃ s t, Mat (pth f u) (pth f v) s t) → Lkd f S a → Lkd f S b → ∃ s t, Mat a b s t := by
    intro f a b hm h1 h2
    obtain ⟨w, hw, s, -, t, m1⟩ := h1 0
    obtain ⟨v, hv, s', -, t', m2⟩ := h2 0
    obtain ⟨r, r', m⟩ := hm w hw v hv
    obtain ⟨q₁, -, m1', -⟩ := m1.symm.later (le_max_left t r)
    obtain ⟨q₂, -, m', -⟩ := m.later (le_max_right t r)
    have m3 := m1'.symm.trans m'
    obtain ⟨q₃, -, m3', -⟩ := m3.symm.later (le_max_left q₂ t')
    obtain ⟨q₄, -, m2', -⟩ := m2.symm.later (le_max_right q₂ t')
    exact ⟨_, _, m3'.symm.trans m2'⟩
  refine ⟨W.flow, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro u (rfl | hu)
    · rw [eP]; exact hx
    · rw [eS u hu]; exact W.nL u hu
  · rintro u (rfl | hu)
    · rw [eP']; exact hy
    · rw [eS' u hu]; exact W.nR u hu
  · rintro u (rfl | hu)
    · rw [eP, eP']; exact ha
    · rw [eS u hu, eS' u hu]; exact W.alt u hu
  · intro u hu v hv s t h
    obtain ⟨w, hw, s', g⟩ := (L u hu).germ s
    obtain ⟨w', hw', t', g'⟩ := (L v hv).germ t
    exact CR.germ g g' (W.cL w hw w' hw' s' t' (g.pos.trans (h.trans g'.pos.symm)))
  · intro u hu v hv s t h
    obtain ⟨w, hw, s', g⟩ := (L' u hu).germ s
    obtain ⟨w', hw', t', g'⟩ := (L' v hv).germ t
    exact CR.germ g g' (W.cR w hw w' hw' s' t' (g.pos.trans (h.trans g'.pos.symm)))
  · intro u hu v hv s t h
    obtain ⟨w, hw, s', g⟩ := (L u hu).germ s
    obtain ⟨w', hw', t', g'⟩ := (L' v hv).germ t
    exact N29_11Fin.NR.germ g g' (W.oL w hw w' hw' s' t' (g.pos.trans (h.trans g'.pos.symm)))
  · intro u hu v hv s t h
    obtain ⟨w, hw, s', g⟩ := (L' u hu).germ s
    obtain ⟨w', hw', t', g'⟩ := (L v hv).germ t
    exact N29_11Fin.NR.germ g g' (W.oR w hw w' hw' s' t' (g.pos.trans (h.trans g'.pos.symm)))
  · intro u hu v hv huv t h
    rcases hv with rfl | hv
    · rcases hu with rfl | hu
      · exact huv rfl
      · rw [qS u hu] at h; exact off u hu t h
    · obtain ⟨w, hw, t', g⟩ := (L u hu).germ t
      rw [← g.pos] at h
      rcases eq_or_ne w v with rfl | hwv
      · exact hne (W.nL w hw) _ h
      · exact W.neL w hw v hv hwv _ h
  · intro u hu v hv huv t h
    rcases hv with rfl | hv
    · rcases hu with rfl | hu
      · exact huv rfl
      · rw [qS' u hu] at h; exact off' u hu t h
    · obtain ⟨w, hw, t', g⟩ := (L' u hu).germ t
      rw [← g.pos] at h
      rcases eq_or_ne w v with rfl | hwv
      · exact hne (W.nR w hw) _ h
      · exact W.neR w hw v hv hwv _ h
  · exact fun u hu v hv => mm W.mL (L u hu) (L v hv)
  · exact fun u hu v hv => mm W.mR (L' u hu) (L' v hv)

/-- **The rays from `p`**, with the close points. -/
theorem exists_world' (W : World k e e' S) (hS : dyadicSeeds ⊤ ⊆ S) (hN : Nets (pth e)) (hN' : Nets (pth e')) (hp : p ∉ S)
    (off : ∀ v ∈ S, ∀ t, pth e v t ≠ p) (off' : ∀ v ∈ S, ∀ t, pth e' v t ≠ p) :
    ∃ (𝒱 : Ultrafilter ℂ) (x y : PlaneRay), (World k (Function.update e p x) (Function.update e' p y) (insert p S) ∧ Lkd e S (pos x p) ∧ Lkd e' S (pos y p)) ∧
      (𝒱 : Filter ℂ) ≤ 𝓝 p ∧ (∀ᶠ w in (𝒱 : Filter ℂ), w ∈ S) ∧ Rp x ∧ Rp y ∧ Nb 𝒱 e p (pos x p) ∧ Nb 𝒱 e' p (pos y p) := by
  have hne : (𝓝[dyadicSeeds ⊤] p).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (dense_dy p)
  let 𝒱 : Ultrafilter ℂ := Ultrafilter.of (𝓝[dyadicSeeds ⊤] p)
  have h1 : (𝒱 : Filter ℂ) ≤ 𝓝[dyadicSeeds ⊤] p := Ultrafilter.of_le _
  have h2 : (𝒱 : Filter ℂ) ≤ 𝓝 p := h1.trans nhdsWithin_le_nhds
  have hd : ∀ᶠ w in (𝒱 : Filter ℂ), w ∈ dy := h1 self_mem_nhdsWithin
  obtain ⟨A, NA, mA⟩ := exists_nb hN (fun w hw => W.nL w (hS hw)) (fun w hw => off w (hS hw)) h2 hd
  obtain ⟨B, NB, mB⟩ := exists_nb hN' (fun w hw => W.nR w (hS hw)) (fun w hw => off' w (hS hw)) h2 hd
  have hT : ∀ᶠ w in (𝒱 : Filter ℂ), Two2 (e w) (e' w) := hd.mono fun w hw => World.two W (hS hw)
  obtain ⟨f, Lf⟩ := NA.lift
  obtain ⟨g, Lg'⟩ := NB.lift
  obtain ⟨Cf, Cg⟩ := cuts_pair Lf Lg' hT
  obtain ⟨x, c, hx, ex⟩ := exists_canonical Cf
  obtain ⟨y, c', hy, ey⟩ := exists_canonical Cg
  have ex : pos x p = A ∘ c := funext fun t => by show x.η t + p = _; rw [ex, Lf.exp]; simp
  have ey : pos y p = B ∘ c' := funext fun t => by show y.η t + p = _; rw [ey, Lg'.exp]; simp
  have Nx : Nb 𝒱 e p (pos x p) := by rw [ex]; exact NA.comp c
  have Ny : Nb 𝒱 e' p (pos y p) := by rw [ey]; exact NB.comp c'
  have lk : ∀ {f : ℂ → PlaneRay} {C : ℝ → ℂ} (c : ℝ ≃o ℝ), (∀ r : ℝ, ∃ w ∈ dy, ∃ s ≤ r, ∃ t, Mat C (pth f w) s t) → Lkd f S (C ∘ c) := fun {f C} c h r₀ => by
    obtain ⟨w, hw, s, hs, t, m⟩ := h (c (r₀ - 1))
    have h4 := mat_reparam c C (c.symm s)
    rw [c.apply_symm_apply] at h4
    exact ⟨w, hS hw, c.symm s, by have : c.symm s ≤ r₀ - 1 := by rwa [c.symm_apply_le]
                                  linarith, t, h4.trans m⟩
  have lx : Lkd e S (pos x p) := by rw [ex]; exact lk c mA
  have ly : Lkd e' S (pos y p) := by rw [ey]; exact lk c' mB
  obtain ⟨D, -, hD⟩ := exists_alt (hx.lg Nx 0) (hy.lg Ny 0) hT
  refine ⟨𝒱, x, y, ⟨world_insert W (hx.nice Nx) (hy.nice Ny) ⟨D, fun m => ?_⟩ hp off off' lx ly, lx, ly⟩, h2, hd.mono fun w hw => hS hw, hx, hy, Nx, Ny⟩
  have := hD m
  simp only [← line_eq_deck] at this
  exact ⟨this.1.1, this.2.1⟩

/-- **The rays from `p`.** -/
theorem exists_world (W : World k e e' S) (hS : dyadicSeeds ⊤ ⊆ S) (hN : Nets (pth e)) (hN' : Nets (pth e')) (hp : p ∉ S)
    (off : ∀ v ∈ S, ∀ t, pth e v t ≠ p) (off' : ∀ v ∈ S, ∀ t, pth e' v t ≠ p) :
    ∃ x y : PlaneRay, World k (Function.update e p x) (Function.update e' p y) (insert p S) ∧ Lkd e S (pos x p) ∧ Lkd e' S (pos y p) := by
  obtain ⟨-, x, y, h, -⟩ := exists_world' W hS hN hN' hp off off'
  exact ⟨x, y, h⟩

end IGBlueprint.Lib.N50_2Fin.LastZ
