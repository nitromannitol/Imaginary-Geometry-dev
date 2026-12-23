import IGBlueprint.Lib.N66_1FinRStr

/-!
# Node 66.1, `ReadStep`: the value at a strand

`strand_read`: a half disc along a curve, off the curve, at a time in the interior of a strand which is not in the countable set `sbad`. The field has one boundary
value near its middle point.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real
open QuantumZipper (Hbar)

namespace IGBlueprint.Lib.N66_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_4Fin (Plate zipMap zipArg zip_plate zip_eq)
open IGBlueprint.Lib.N42_1Fin (Reg)
open IGBlueprint.Lib.N62_8Fin
open IGBlueprint.Lib.N43_1Fin (Rst)
open IGBlueprint.Lib.N59_1Fin (Tested inv inv_mem inv_right inv_left inv_diff open_image)

variable {C : Set Sample} {k e r₀ T : ℝ} {ω G : HField} {c : ℝ → ℂ} {i j : ℝ} {f : ℂ → ℂ} {θ : ℂ → ℝ} {X : Stage} {w : Word} {S₀ : Set ℂ} {a₀ : ℂ} {s : ℝ → ℝ≥0}
  {Ξ : ℂ → ℂ} {A : ℂ → ℝ} {r : ℝ} {σ : Side} {κ : ℝ → ℝ}

/-- **The value at a strand.** -/
theorem strand_read (S : Strand C k ω c i j f θ X w G e r₀ S₀ a₀ s) (D : Disc c T Ξ A r σ κ) (hT : T ∈ Ioo i j)
    (hb : T ∉ sbad c i j f X w) :
    ∃ v, ∃ r' ∈ Ioc 0 r, boundaryValue (coordField (hCap r') Ξ A (chi k) ω) (Ioo (-r') r') v := by
  have hc := S.one
  obtain ⟨r₁, hr₁, k1, k2, q, x₀, hx₀, hx₀0, hsq, hqH, hq0, hlt⟩ := S.setup D hT
  set Q := (q : ℝ).toNNReal with hQ
  have hX := S.good.reg
  have hP := S.slit.plate
  have hκ₀ := Ioo_subset_Icc_self (k1 x₀ hx₀)
  have hQl : (Q : ℝ≥0∞) < X.life := by rw [← hsq]; exact S.lt _ hκ₀
  obtain ⟨R, ho, hrg, hR⟩ : Rst X (later X w Q) Q ∧ (X.reword w Q).ordered ∧ Reg (X.reword w Q) (later X w Q) ∧ Reads k (X.reword w Q) (X.active k G Q) :=
    S.good.rat q hq0 hQl
  have hr₁r := hr₁.2
  have hsub : Ioo (-r₁) r₁ ⊆ Ioo (-r) r := Ioo_subset_Ioo (by linarith) hr₁r
  have hc₀ : Ξ (x₀ : ℝ) = f (X.η Q) := by rw [D.run _ (hsub hx₀), S.run _ hκ₀, hsq]
  have hnb : (𝓝[halfDisk r₁] (x₀ : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (real_closure hx₀)
  have hΞ₀ : Tendsto Ξ (𝓝[halfDisk r₁] (x₀ : ℂ)) (𝓝 (f (X.η Q))) := by
    rw [← hc₀]; exact (D.cont _ (mem_base (hsub hx₀))).mono (half_base.trans (base_mono' hr₁r))
  have hQf : f (X.η Q) ∈ f '' H := ⟨_, hqH, rfl⟩
  -- the half disc is in the image of `f`
  have hg1 : Ξ '' halfDisk r₁ ⊆ f '' H := by
    refine S.slit.grab ((half_convex r₁).isPreconnected.image _ (D.diff.continuousOn.mono (half_mono hr₁r))) ?_ ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩; exact D.up (half_mono hr₁r hz)
    · rintro _ ⟨z, hz, rfl⟩; exact k2 z (half_base hz)
    · obtain ⟨z, hz, hz'⟩ := ((hΞ₀.eventually ((open_image hP).mem_nhds hQf)).and self_mem_nhdsWithin).exists
      exact ⟨_, ⟨z, hz', rfl⟩, hz⟩
  have hg1' : ∀ z ∈ halfDisk r₁, Ξ z ∈ f '' H := fun z hz => hg1 ⟨z, hz, rfl⟩
  -- and its preimage is in the domain which is left at the time `Q`
  have hg2 : (inv f ∘ Ξ) '' halfDisk r₁ ⊆ zipMap X Q '' H := by
    refine tip_grab hX R hqH ((half_convex r₁).isPreconnected.image _ ((inv_diff hP).continuousOn.comp (D.diff.continuousOn.mono (half_mono hr₁r)) hg1')) ?_ ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩; exact inv_mem (hg1' z hz)
    · rintro _ ⟨z, hz, rfl⟩ ⟨v, hv, h⟩
      have hvj : v ≤ s j := by
        refine le_trans (b := Q) hv.2 ?_
        rw [← hsq]
        exact S.mono.monotoneOn hκ₀ ⟨hT.1.le.trans hT.2.le, le_rfl⟩ hκ₀.2
      obtain ⟨t, ht, h1⟩ := S.past v hvj
      refine D.off z (half_mono hr₁r hz) t ht ?_
      rw [h1, h, Function.comp_apply, inv_right (hg1' z hz)]
    · have h1 : Tendsto (inv f ∘ Ξ) (𝓝[halfDisk r₁] (x₀ : ℂ)) (𝓝 (X.η Q)) := by
        have h2 := ((inv_diff hP).continuousOn.continuousAt ((open_image hP).mem_nhds hQf)).tendsto
        rw [inv_left hP hqH] at h2
        exact h2.comp hΞ₀
      exact mem_closure_of_tendsto h1 (by filter_upwards [self_mem_nhdsWithin] with z hz using ⟨z, hz, rfl⟩)
  -- the composite chart
  have hZ := zip_plate hX R.pos R.lt.le
  have hF := hP.comp hZ
  have hz0 := zip_zero hX R.pos R.lt
  have hgr : Ξ '' halfDisk r₁ ⊆ (f ∘ zipMap X Q) '' H := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨y, hy, h⟩ := hg2 ⟨z, hz, rfl⟩
    exact ⟨y, hy, by rw [Function.comp_apply, h, Function.comp_apply, inv_right (hg1' z hz)]⟩
  -- the smaller half disc before the time `Q`
  have hr₂ : 0 < |x₀| := abs_pos.2 hx₀0
  have hr₂₁ : |x₀| ≤ r₁ := (abs_lt.2 hx₀).le
  have D' := D.small hr₂ (hr₂₁.trans hr₁r)
  have hsm : ∀ x ∈ Ioo (-|x₀|) |x₀|, x ∈ Ioo (-r₁) r₁ := fun x hx => ⟨by linarith [hx.1], hx.2.trans_le hr₂₁⟩
  have hre : ∀ x ∈ Ioo (-|x₀|) |x₀|, Ξ (x : ℝ) ∉ (f ∘ zipMap X Q) '' H := by
    rintro x hx ⟨z, hz, h⟩
    have hxI := Ioo_subset_Icc_self (k1 x (hsm x hx))
    have h1 : s (κ x) < Q := by rw [← hsq]; exact S.mono hxI hκ₀ (hlt x (abs_lt.2 hx))
    rw [D.run _ (hsub (hsm x hx))] at h
    have hfr := S.free _ hxI
    have h2 : f (zipMap X Q z) = f (X.η (s (κ x))) := h.trans (S.run _ hxI)
    rcases (reg_im hX (S.lt _ hxI).le).eq_or_lt with h3 | h3
    · have h4 : X.η (s (κ x)) = ((X.η (s (κ x))).re : ℂ) := Complex.ext (by simp) (by simp [← h3])
      have h5 : 0 < (f (X.η (s (κ x)))).im := by rw [← h2]; exact hP.up (hZ.up hz)
      rw [S.run _ hxI] at hfr
      rcases eq_or_ne (X.η (s (κ x))).re 0 with h6 | h6
      · rw [h4, h6, Complex.ofReal_zero, S.slit.tip] at hfr
        exact hfr S.slit.mem
      · obtain ⟨σ', hs⟩ := N42_1Fin.exists_side h6
        rw [h4] at hfr h5
        rcases S.slit.bd σ' _ hs with h7 | h7
        · exact hfr h7
        · rw [h7.1] at h5; exact lt_irrefl _ h5
    · exact zip_off R hX hz h1.le (hP.inj (hZ.up hz) h3 h2)
  -- the readings
  obtain ⟨v, r', hr', hv⟩ := wall_read (g := shift ω e) (χ := chi k) hF (fun p hp => by
    have h1 : c T = f (zipMap X Q p) := by
      have := D.run 0 (hsub (hsm 0 ⟨by linarith, hr₂⟩))
      rw [D.at_] at this
      rw [← this]; exact hp.symm
    have hp0 : p ≠ 0 := by
      rintro rfl
      rw [Complex.ofReal_zero, hz0, ← hc₀, D.run _ (hsub hx₀)] at h1
      have h2 := hc (Ioo_subset_Icc_self hT) hκ₀ h1
      have h3 := hlt 0 (by rw [abs_zero]; exact hr₂)
      rw [D.at_] at h3
      exact h3.ne h2
    obtain ⟨σ', J, v, hO, hpJ⟩ := exists_open ho hp0 fun hm => hb ⟨Ioo_subset_Icc_self hT, q, p, hm, h1⟩
    refine ⟨J, hO.1, hpJ, σ'.sign * lam k * (1 + v), ?_⟩
    have h2 := hR σ' J v hO
    have e1 : X.active k G Q = coordField hWin (zipMap X Q) (zipArg X Q) (chi k) G :=
      N4_6FieldRead.pullAdd_congr_on G (fun z hz => (zip_eq hX R.lt.le hz).symm) fun z _ => by simp only [zipArg]; ring
    rw [e1, S.fld, N14_1.coordField_comp_on (chi k) hP.hol hP.inj hP.up hP.lift.1 hZ.hol hZ.inj hZ.up hZ.lift.1 (fun _ _ => rfl) (fun _ _ => rfl)] at h2
    exact h2) D'.pos D'.cont D'.diff D'.inj ((image_mono (half_mono hr₂₁)).trans hgr) hre D'.lift
  have hcap : halfDisk r' ⊆ halfDisk |x₀| := half_mono hr'.2
  have hsh' := N53_1Fin.coord_sh (U := hWin) (V := hCap r') (f := Ξ) (α := A) (by rw [cap_pts]; exact D'.diff.mono hcap) (by rw [cap_pts]; exact D'.inj.mono hcap)
    (by rw [cap_pts]; exact D'.up.mono_left hcap) (by rw [cap_pts]; exact D'.lift.1.mono hcap) (chi k) ω e
  rw [hsh'] at hv
  have h3 := bv_shift (c := -e) hv
  rw [N25_2Pin.shift_shift, add_neg_cancel, N25_2Pin.shift_zero] at h3
  exact ⟨_, r', ⟨hr'.1, hr'.2.trans (hr₂₁.trans hr₁r)⟩, h3⟩

end IGBlueprint.Lib.N66_1Fin
