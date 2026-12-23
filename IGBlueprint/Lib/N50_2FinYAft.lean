import IGBlueprint.Lib.N50_2FinYHub
import IGBlueprint.Lib.N50_2FinYPik
import IGBlueprint.Lib.N50_2FinYTyp
import IGBlueprint.Lib.N50_2FinZMrk

/-!
# Node 50.2, step `LowStep`: the lower disks of a new point, from the image under a similarity

`carry`: a disk is carried by a similarity to a disk of a close mark of the image contour. `aft_det`: if the image field is typical for the similarity, then
each scaled lower disk of the place `p` has the field and the block of a typical disk, up to an index shift.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N50_2Fin.LowY

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N50_2Fin.LastZ
open IGBlueprint.Lib.N34_5Fin (wls Geo)
open IGBlueprint.Lib.N36_2Fin (prj Fit)

variable {k K : ℝ} {c₁ c₂ : Contour} {a β z : ℂ} {κ τ : ℝ} {q : ℕ → ℂ} {L R : ℕ → Ray} {d : Walls} {s : Side} {l : Lens} {Ψ : HField → Prop}

/-- **The image of a disk** is a disk of a close mark. -/
theorem carry (h2 : 2 < k) (G : Geo k q L R c₁) (hD : dyadicSeeds ⊤ ⊆ range q) (hl : Len c₂ z k d s l) (hS : Sm c₂ (c₂.through z) z) (ha : a ≠ 0)
    (hκ : 0 < κ) (hc : ∀ t, a * c₂.η t + β = c₁.η (κ * t + τ)) :
    ∃ (j : ℕ) (l₁ : Lens), l₁.atWalls k (wls (L j) (R j)) s ∧ l₁.scaled ∧
      points (l₁.window (q j)) = (fun z => a * z + β) '' points (l.window z) ∧
      ∃ σ : ℝ, 0 < σ ∧ ∀ x ∈ H, a * (l.project x + z) + β = l₁.project (σ * x) + q j := by
  have hU : IsComp (sd c₂ (c₂.through z) s) (points (l.window z)) := by
    rw [← hl.side]; exact (hl.disk.2.2 l hl.at_).2.2.1
  obtain ⟨ρ, hρ, hp⟩ := pick_sim hl.area.1 ha hκ hc (fun r hr => (hl.once r).1 hr) ((hl.once _).2 rfl) hS hU
  obtain ⟨w, hw, hwd⟩ := N32_1Fin.dense_dy.inter_open_nonempty _ isOpen_ball ⟨a * z + β, mem_ball_self hρ⟩
  obtain ⟨j, rfl⟩ := hD hwd
  obtain ⟨E, E', W, F, -, -⟩ := G.world
  obtain ⟨t1, t2⟩ := thr F (mem_range_self j)
  have h3 := hp (c₁.through (q j)) (by rw [(t2 _).2 rfl]; exact hw)
  rw [← side_eq W hD F (mem_range_self j) s] at h3
  obtain ⟨l₁, h4, h5, h6⟩ := (G.many h2 j s).2.1 _ h3
  exact ⟨j, l₁, h4, h5, h6, (geo_len G h2 hD h4).chart hl ha hκ hc h6⟩

/-- **The lower disk of the place**, from the image. -/
theorem aft_det (hk : flowing (dual K)) (h2 : 2 < dual K) (G : Geo (dual K) q L R c₁) (hD : dyadicSeeds ⊤ ⊆ range q) (ha : a ≠ 0) (hκ : 0 < κ)
    (hc : ∀ t, a * c₂.η t + β = c₁.η (κ * t + τ)) {h h₁ : PlaneField} {m₀ : ℤ}
    (hh : h = shift (pullAdd ⊤ (fun z => a * z) (fun _ => -chi (dual K) * a.arg) (moveField ⊤ β 0 h₁)) (m₀ * period (dual K)))
    {y u : ℂ} (hy : a * y + β = y) (hu : u ∈ H) {g : ℕ → ℤ}
    (hT : ∀ v, v ∈ range planeList → v ≠ 0 → ∀ i j (C l : Lens), Fit (dual K) (L i) (R i) C → y ∈ points (C.window (q i)) →
      l.atWalls (dual K) (wls (L j) (R j)) .left → l.scaled → plq C (q i) y u + a * v ∈ points (l.window (q j)) →
        Good K Ψ ‖Function.invFunOn (prj l (q j)) H (plq C (q i) y u + a * v)‖⁻¹ (l.lowerField (dual K) (q j) (shift h₁ (g j * period (dual K)))) ∧
          l.lowerBlock (q j) c₁ = pairedFill K (l.lowerField (dual K) (q j) (shift h₁ (g j * period (dual K)))))
    -- the upper disk
    {C : Lens} {d₀ : Walls} (hC : Len c₂ z (dual K) d₀ .right C) (hS : Sm c₂ (c₂.through z) z) {ζ₀ : ℂ} (hζ : ζ₀ ∈ H) (hζ1 : ‖ζ₀‖ = 1)
    (hyC : C.project ζ₀ + z = y)
    -- the lower disk
    {p : ℂ} (hp : C.project u + z = p) (hl : Len c₂ p (dual K) d .left l) (hS' : Sm c₂ (c₂.through p) p) (hs : l.scaled) :
    ∃ m : ℤ, Lows K Ψ l p c₂ h m := by
  obtain ⟨i, C', b1, b2, b3, σ, hσ, b4⟩ := carry h2 G hD hC hS ha hκ hc
  obtain ⟨j, l₁, d1, d2, d3, ρ, hρ, d4⟩ := carry h2 G hD hl hS' ha hκ hc
  have inv : ∀ {l : Lens} {j : ℕ} {s : Side}, l.atWalls (dual K) (wls (L j) (R j)) s → ∀ {x w : ℂ}, x ∈ H → l.project x + q j = w →
      Function.invFunOn (prj l (q j)) H w = x := fun {l j s} hl {x w} hx hw => by
    have i₀ : InjOn (prj l (q j)) H := fun x hx y hy h => inj_lens (geo_len G h2 hD hl) hx hy (add_right_cancel h)
    have hm : w ∈ prj l (q j) '' H := ⟨x, hx, hw⟩
    exact i₀ (Function.invFunOn_mem hm) hx ((Function.invFunOn_eq hm).trans hw.symm)
  have nrm : ∀ {t : ℝ} {x : ℂ}, 0 < t → ‖x‖ = 1 → ‖(t : ℂ) * x‖ = t := fun {t x} ht hx => by
    rw [norm_mul, hx, mul_one, Complex.norm_real, Real.norm_of_nonneg ht.le]
  have m1 : C'.project (σ * ζ₀) + q i = y := by rw [← b4 _ hζ, hyC, hy]
  have hyW : y ∈ points (C'.window (q i)) := by rw [b3]; exact ⟨y, hyC ▸ hC.cel.bij.mapsTo hζ, hy⟩
  have m2 : plq C' (q i) y u = a * p + β := by
    unfold plq
    rw [inv b1 (N36_2Fin.Scl.smul_H hσ hζ) m1, nrm hσ hζ1]
    show C'.project (σ * u) + q i = _
    rw [← b4 _ hu, hp]
  obtain ⟨ζ₁, e1, e2, e3⟩ := hs
  have m3 : plq C' (q i) y u + a * l.project ζ₁ = l₁.project (ρ * ζ₁) + q j := by rw [m2, ← d4 _ e1]; ring
  have m4 := hT (l.project ζ₁) (by rw [e3]; exact mem_range_self _) (Complex.exp_ne_zero _) i j C' l₁ ⟨b1, b2⟩ hyW d1 d2 (by
    rw [m3]; exact (geo_len G h2 hD d1).cel.bij.mapsTo (N36_2Fin.Scl.smul_H hρ e1))
  rw [m3, inv d1 (N36_2Fin.Scl.smul_H hρ e1) rfl, nrm hρ e2] at m4
  rw [hh]
  exact low_det hk.1 (geo_len G h2 hD d1) hl ha hκ hc d3 m4.2 hρ d4 m4.1 m₀

end IGBlueprint.Lib.N50_2Fin.LowY
