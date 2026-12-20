import IGBlueprint.Lib.N22_1CutoffPatch
import IGBlueprint.Lib.N22_1GivenRecodeSigma

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal
open LQGMetric InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N25_2

/-- A smooth partition of unity recovers the full ambient distribution
from its two overlapping restrictions. The map is defined and Borel
on the entire product of field spaces. -/
def glue_field {U A E : Window} {g : ℂ→ℝ} (hg : smooth g)
    (hA : points U∩tsupport g⊆points A)
    (hE : points U∩tsupport (fun z=>1-g z)⊆points E) (T : Fld A×Fld E) : Fld U :=
  T.1.comp (cutoff_test_to_window hg hA)+T.2.comp (cutoff_test_to_window (contDiff_const.sub hg) hE)

theorem measurable_glue_field {U A E : Window} {g : ℂ→ℝ} (hg : smooth g)
    (hA : points U∩tsupport g⊆points A)
    (hE : points U∩tsupport (fun z=>1-g z)⊆points E) :
    Measurable (glue_field hg hA hE) := by
  apply measurable_distOn_iff.2
  intro φ
  change Measurable (fun T : Fld A×Fld E=>T.1 (cutoff_test_to_window hg hA φ)+
    T.2 (cutoff_test_to_window (contDiff_const.sub hg) hE φ))
  exact ((measurable_distOn_apply _).comp measurable_fst).add ((measurable_distOn_apply _).comp measurable_snd)

theorem glue_field_restrict {U A E : Window} (hAU : A≤U) (hEU : E≤U)
    {g : ℂ→ℝ} (hg : smooth g)
    (hA : points U∩tsupport g⊆points A)
    (hE : points U∩tsupport (fun z=>1-g z)⊆points E) (T : Fld U) :
    glue_field hg hA hE (restrictDist A T,restrictDist E T)=T := by
  apply fld_ext
  intro φ
  change T (testIncl A U (cutoff_test_to_window hg hA φ))+
    T (testIncl E U (cutoff_test_to_window (contDiff_const.sub hg) hE φ))=T φ
  rw [←map_add]
  congr 1
  ext z
  change (testIncl A U (cutoff_test_to_window hg hA φ)) z +
    (testIncl E U (cutoff_test_to_window (contDiff_const.sub hg) hE φ)) z=φ z
  rw [show (testIncl A U (cutoff_test_to_window hg hA φ)) z=φ z*g z from
      congrFun (coe_testIncl hAU _) z,
    show (testIncl E U (cutoff_test_to_window (contDiff_const.sub hg) hE φ)) z=φ z*(1-g z) from
      congrFun (coe_testIncl hEU _) z]
  ring

/-- If the exterior given the retained field uses only the shared
collar, one Borel kernel on the retained field reassembles the entire
field. The same kernel serves every law with that exterior read. -/
theorem given_glued_field {U A E Y : Window} (hAU : A≤U) (hEU : E≤U)
    {g : ℂ→ℝ} (hg : smooth g)
    (hA : points U∩tsupport g⊆points A)
    (hE : points U∩tsupport (fun z=>1-g z)⊆points E)
    {P : Measure (Fld U)} [SigmaFinite (P.map (restrictDist A))]
    (L : Kernel (Fld Y) (Fld E)) [IsMarkovKernel L]
    (hL : Given P (restrictDist A) (restrictDist E)
      (L.comap (restrictDist Y : Fld A→Fld Y) (measurable_restrictDist Y))) :
    let J := L.comap (restrictDist Y : Fld A→Fld Y) (measurable_restrictDist Y)
    let K := (Kernel.id ×ₖ J).map (glue_field hg hA hE)
    Given P (restrictDist A) id K := by
  intro J K
  have hG := measurable_glue_field hg hA hE
  have hKm : IsMarkovKernel K := Kernel.IsMarkovKernel.map _ hG
  letI := hKm
  have hK (x : Fld A) : (J x).map (fun y=>glue_field hg hA hE (x,y))=K x := by
    rw [show K=(Kernel.id ×ₖ J).map (glue_field hg hA hE) from rfl,
      Kernel.map_apply _ hG,Kernel.prod_apply,Kernel.id_apply,Measure.dirac_prod,Measure.map_map hG measurable_prodMk_left]
    rfl
  have h := given_recode_sigmaFinite (measurable_restrictDist A) (measurable_restrictDist E)
    (show Given P (restrictDist A) (restrictDist E) J from hL) measurable_id hG K (ae_of_all _ hK)
  have he : (fun T : Fld U=>glue_field hg hA hE (restrictDist A T,restrictDist E T))=id :=
    funext (glue_field_restrict hAU hEU hg hA hE)
  simpa only [Function.id_comp,he] using h

end IGBlueprint.Lib.N22_1
