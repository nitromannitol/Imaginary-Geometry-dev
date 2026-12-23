import IGBlueprint.S46DualData
import IGBlueprint.Lib.N45_1Fin

/-!
# Node 46.3: a traversal in its own clock

`rpt d`: the traversal `d` with the capacity time as parameter. It is again valid, its time is the identity, and it has the same driver and the
same separator.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal Real

namespace IGBlueprint.Lib.N46_3Fin

open IGBlueprint InwardLift

variable {d : InwardLift} {s t : ℝ} {w v : ℝ → ℝ}

/-- The traversal in the clock of capacity. -/
def rpt (d : InwardLift) : InwardLift := ⟨d.X ∘ d.phys, d.liftAt⟩

theorem time_phys (hc : d.clock) (s : ℝ) : d.time (d.phys s) = s := Function.rightInverse_invFun hc.2.2.1 s

theorem phys_time (hc : d.clock) (t : ℝ) : d.phys (d.time t) = t := hc.1.injective (time_phys hc _)

/-- The clock as an order isomorphism. -/
def physIso (hc : d.clock) : ℝ ≃o ℝ := (hc.1.orderIsoOfSurjective _ hc.2.2.1).symm

theorem physIso_eq (hc : d.clock) : ⇑(physIso hc) = d.phys := funext fun s => by
  refine hc.1.injective ?_
  rw [time_phys hc]
  exact (hc.1.orderIsoOfSurjective _ hc.2.2.1).apply_symm_apply s

theorem phys_mono (hc : d.clock) : StrictMono d.phys := physIso_eq hc ▸ (physIso hc).strictMono

theorem phys_cont (hc : d.clock) : Continuous d.phys := physIso_eq hc ▸ (physIso hc).continuous

theorem phys_surj (hc : d.clock) : Function.Surjective d.phys := physIso_eq hc ▸ (physIso hc).surjective

theorem phys_top (hc : d.clock) : Tendsto d.phys atTop atTop := physIso_eq hc ▸ (physIso hc).tendsto_atTop

theorem phys_bot (hc : d.clock) : Tendsto d.phys atBot atBot := physIso_eq hc ▸ (physIso hc).tendsto_atBot

theorem phys_image (hc : d.clock) (s : ℝ) : d.phys '' Iic s = Iic (d.phys s) := by
  rw [← physIso_eq hc]; exact (physIso hc).image_Iic s

theorem rpt_dom (hc : d.clock) (s : ℝ) : (rpt d).dom s = d.regionAt s := by
  show connectedComponentIn ((d.X ∘ d.phys) '' Iic s)ᶜ 0 = connectedComponentIn (d.X '' Iic (d.phys s))ᶜ 0
  rw [image_comp, phys_image hc]

theorem rpt_time (hc : d.clock) : (rpt d).time = id := funext fun s => by
  show Classical.epsilon (fun s' => ∃ F, normalizedDisk (win ((rpt d).dom s)) s' F) = s
  rw [rpt_dom hc]
  exact time_phys hc s

theorem rpt_phys (hc : d.clock) : (rpt d).phys = id := funext fun s => by
  have h : Function.LeftInverse (Function.invFun (id : ℝ → ℝ)) id := Function.leftInverse_invFun Function.injective_id
  show Function.invFun (rpt d).time s = s
  rw [rpt_time hc]
  exact h s

theorem rpt_region (hc : d.clock) (s : ℝ) : (rpt d).regionAt s = d.regionAt s := by
  show (rpt d).dom ((rpt d).phys s) = _
  rw [rpt_phys hc]; exact rpt_dom hc s

theorem rpt_lift (hc : d.clock) : (rpt d).liftAt = d.liftAt := funext fun s => by
  show d.liftAt ((rpt d).phys s) = _
  rw [rpt_phys hc]; rfl

theorem rpt_f (hc : d.clock) (s : ℝ) : (rpt d).f s = d.f s := by
  unfold InwardLift.f
  rw [rpt_region hc]

theorem rpt_impression (hc : d.clock) (s : ℝ) : (rpt d).impression s = d.impression s := by
  funext x
  unfold InwardLift.impression
  rw [rpt_f hc]

theorem rpt_tip (hc : d.clock) (s : ℝ) : (rpt d).X ((rpt d).phys s) = d.X (d.phys s) := by rw [rpt_phys hc]; rfl

theorem rpt_copy (hc : d.clock) (s : ℝ) (j : ℤ) : (rpt d).prefixCopy s j = d.prefixCopy s j := by
  unfold InwardLift.prefixCopy
  rw [rpt_phys hc, ← phys_image hc]
  show deck j '' ((d.L ∘ d.phys) '' Iic s) = _
  rw [image_comp]

theorem rpt_clock (hc : d.clock) : (rpt d).clock := by
  refine ⟨rpt_time hc ▸ strictMono_id, rpt_time hc ▸ continuous_id, rpt_time hc ▸ Function.surjective_id, fun s => ?_⟩
  rw [rpt_region hc, rpt_f hc]
  exact hc.2.2.2 s

theorem rpt_drives (h : d.drives w) : (rpt d).drives w := by
  have hc := h.1
  refine ⟨rpt_clock hc, h.2.1, fun s => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := h.2.2 s
  simp only [rpt_f hc, rpt_impression hc, rpt_tip hc, rpt_lift hc]
  exact ⟨h1, h2, h3, h4⟩

theorem rpt_test (hc : d.clock) {x y : ℝ} : (rpt d).test s x y ↔ d.test s x y := by
  unfold InwardLift.test
  simp only [rpt_copy hc, rpt_impression hc]

theorem rpt_separator (hc : d.clock) (h : d.separator w v) : (rpt d).separator w v := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, h3.imp ?_ ?_⟩
  · rintro ⟨a, b⟩
    refine ⟨fun s => ?_, fun s => ?_⟩
    · rw [rpt_region hc]; exact a s
    · rw [rpt_f hc]; exact b s
  · rintro ⟨⟨a, b⟩, c⟩
    refine ⟨⟨fun s => ?_, ?_⟩, fun s x hx => c s x ((rpt_test hc).1 hx)⟩
    · rw [rpt_region hc]; exact a s
    · simp only [rpt_test hc]; exact b

theorem rpt_valid (hd : d.valid) (hc : d.clock) : (rpt d).valid := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hd
  have hm := phys_mono hc
  refine ⟨h1.comp (phys_cont hc), h2.comp (phys_bot hc), h3.comp (phys_top hc), h4.comp (phys_cont hc), fun s => h5 _, fun s t hst => ?_, ?_⟩
  · rw [rpt_dom hc, rpt_dom hc]; exact h6 _ _ (hm hst)
  · have e : {t | (rpt d).nearFuture t} = d.phys ⁻¹' {t | d.nearFuture t} := by
      ext s
      have key : ∀ {a b : ℝ}, MapsTo d.phys (Icc a b) (Icc (d.phys a) (d.phys b)) := fun {a b} x hx => ⟨hm.monotone hx.1, hm.monotone hx.2⟩
      constructor
      · intro h u hu ε hε
        obtain ⟨u', rfl⟩ := phys_surj hc u
        obtain ⟨v, a1, a2, a3⟩ := h u' (hm.lt_iff_lt.1 hu) ε hε
        have ht : ∀ {r}, r ∈ Icc (d.phys s) (d.phys u') → d.time r ∈ Icc s u' := fun {r} hr => by
          rw [← time_phys hc s, ← time_phys hc u']
          exact ⟨hc.1.monotone hr.1, hc.1.monotone hr.2⟩
        refine ⟨v ∘ d.time, a1.comp hc.2.1.continuousOn fun r hr => ht hr, fun r hr => ?_, fun r hr => ?_⟩
        · rw [show d.dom (d.phys s) = (rpt d).dom s from (rpt_dom hc s).symm]; exact a2 (ht hr)
        · have := a3 _ (ht hr)
          rwa [show (rpt d).X (d.time r) = d.X r by show d.X (d.phys (d.time r)) = _; rw [phys_time hc]] at this
      · intro h u hu ε hε
        obtain ⟨v, a1, a2, a3⟩ := h (d.phys u) (hm hu) ε hε
        refine ⟨v ∘ d.phys, a1.comp (phys_cont hc).continuousOn key, fun r hr => ?_, fun r hr => a3 _ (key hr)⟩
        rw [rpt_dom hc]; exact a2 (key hr)
    rw [e, ← physIso_eq hc]
    exact h7.preimage (physIso hc).toHomeomorph.isOpenMap

end IGBlueprint.Lib.N46_3Fin
