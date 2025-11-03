import os

# 配置路径
lean_dir = "/opt/tiger/swalm_agent/FATE-M/FATEM"
output_imports_file = "/opt/tiger/swalm_agent/FATE-M/Main.lean"

# 收集所有 .lean 文件名（不含扩展名）
imports = []
for filename in sorted(os.listdir(lean_dir)):
    if filename.endswith(".lean"):
        module_name = filename[:-5]  # 移除 .lean
        # 可选：跳过非标识符名称（如纯数字），但根据你的需求保留
        imports.append(f"import FATEM.{module_name}")

# 写入到输出文件
with open(output_imports_file, "w", encoding="utf-8") as f:
    f.write("\n".join(imports))

print(f"✅ 已生成 {len(imports)} 条 import 语句，保存至: {output_imports_file}")