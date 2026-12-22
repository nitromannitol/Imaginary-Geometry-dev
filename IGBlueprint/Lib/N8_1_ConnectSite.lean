import IGBlueprint.Lib.N8_1Words
import IGBlueprint.Lib.N61_1B
import IGBlueprint.Lib.N8_1_PassSites

/-!
# The connecting site moves with the words of one pass (8.1, card 08).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N8_1StageAlign

open IGBlueprint IGBlueprint.Lib N8_2PassPrem N7_3Base

theorem connect_site {s : Side} {w : Word} {v : ℕ → Word}
    (hw : w.ordered) {f : ℕ → ℝ → ℝ} (h0 : ∀ n, f n 0 = 0)
    (ht : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 x))
    (he : ∀ n d, (v n).atSide d = (w.atSide d).map (fun p => (f n p.1,p.2)))
    (ho : ∀ᶠ n in atTop, StrictMonoOn (f n) (↑w.breaks : Set ℝ))
    (hne : (w.sites s ∩ s.ray).Nonempty) :
    let x := N7_3Geometry.connectX s w
    x ∈ w.sites s ∩ s.ray ∧
      (∀ᶠ n in atTop, N7_3Geometry.connectX s (v n) = f n x) ∧
      Tendsto (fun n => N7_3Geometry.connectX s (v n)) atTop (𝓝 x) := by
  intro x
  have hfin : (w.sites s ∩ s.ray).Finite := (N7_3Base.finite_sites s w).subset inter_subset_left
  obtain ⟨y, hyA, hymin⟩ := Set.exists_min_image _ (fun z : ℝ => |z|) hfin hne
  have hsa : ∀ z ∈ s.ray, s.sign * |z| = z := by
    intro z hz
    cases s
    · have h : z < 0 := by simpa [Side.ray, Side.sign] using hz
      simp [Side.sign, abs_of_neg h]
    · have h : 0 < z := by simpa [Side.ray, Side.sign] using hz
      simp [Side.sign, abs_of_pos h]
  have hcon : ∀ (u : Word) (z : ℝ), z ∈ u.sites s ∩ s.ray →
      (∀ b ∈ u.sites s ∩ s.ray, |z| ≤ |b|) → N7_3Geometry.connectX s u = z := by
    intro u z hz hmin
    have hl : IsLeast ((fun a : ℝ => |a|) '' (u.sites s ∩ s.ray)) |z| :=
      ⟨mem_image_of_mem _ hz, by rintro _ ⟨b, hb, rfl⟩; exact hmin b hb⟩
    unfold N7_3Geometry.connectX
    rw [hl.csInf_eq, hsa z hz.2]
  have hxy : x = y := hcon w y hyA hymin
  have hbr : ∀ z ∈ w.sites s, z ∈ (↑w.breaks : Set ℝ) := by
    rintro z ⟨b, hb⟩
    rw [Finset.mem_coe, Word.breaks, Finset.mem_insert, List.mem_toFinset, List.mem_map]
    refine Or.inr ⟨(z,b), ?_, rfl⟩
    rw [List.mem_append]
    cases s
    · exact Or.inl hb
    · exact Or.inr hb
  have h0m : (0 : ℝ) ∈ (↑w.breaks : Set ℝ) := by simp [Word.breaks]
  have hgood : ∀ᶠ n in atTop, N7_3Geometry.connectX s (v n) = f n x := by
    filter_upwards [ho] with n hn
    rw [hxy]
    have hiff : ∀ z ∈ w.sites s, (f n z ∈ s.ray ↔ z ∈ s.ray) := by
      intro z hz
      have hzb := hbr z hz
      have hneg : f n z < 0 ↔ z < 0 := by
        have h := hn.lt_iff_lt hzb h0m
        rwa [h0] at h
      have hpo : 0 < f n z ↔ 0 < z := by
        have h := hn.lt_iff_lt h0m hzb
        rwa [h0] at h
      cases s
      · simpa [Side.ray, Side.sign] using hneg
      · simpa [Side.ray, Side.sign] using hpo
    have himg : (v n).sites s = f n '' w.sites s := by
      ext z
      constructor
      · rintro ⟨b, hb⟩
        rw [he n s, List.mem_map] at hb
        obtain ⟨p, hp, hpe⟩ := hb
        exact ⟨p.1, ⟨p.2, hp⟩, congrArg Prod.fst hpe⟩
      · rintro ⟨z', ⟨b, hb⟩, rfl⟩
        refine ⟨b, ?_⟩
        rw [he n s, List.mem_map]
        exact ⟨(z', b), hb, rfl⟩
    have hfr : f n y ∈ s.ray := (hiff y hyA.1).mpr hyA.2
    refine hcon (v n) (f n y) ⟨himg ▸ mem_image_of_mem _ hyA.1, hfr⟩ ?_
    rintro b ⟨hb, hbray⟩
    rw [himg] at hb
    obtain ⟨z, hz, rfl⟩ := hb
    have hzr : z ∈ s.ray := (hiff z hz).mp hbray
    have hyz : |y| ≤ |z| := hymin z ⟨hz, hzr⟩
    have hyr := hyA.2
    have e1 := hsa y hyr
    have e2 := hsa z hzr
    have e3 := hsa _ hfr
    have e4 := hsa _ hbray
    cases s
    · simp only [Side.sign] at e1 e2 e3 e4
      have hle : f n z ≤ f n y := hn.monotoneOn (hbr z hz) (hbr y hyA.1) (by linarith)
      linarith
    · simp only [Side.sign] at e1 e2 e3 e4
      have hle : f n y ≤ f n z := hn.monotoneOn (hbr y hyA.1) (hbr z hz) (by linarith)
      linarith
  refine ⟨hxy ▸ hyA, hgood, (ht x).congr' (hgood.mono fun n h => h.symm)⟩

end IGBlueprint.Lib.N8_1StageAlign
