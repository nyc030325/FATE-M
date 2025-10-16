import shutil
import re

file_path = "/Users/bytedance/BFS-Prover-V2/Main.lean"

# 创建备份
backup_path = file_path + ".bak"
shutil.copy2(file_path, backup_path)

# 读取文件
with open(file_path, 'r', encoding='utf-8') as f:
    lines = f.readlines()

# 修改每一行
new_lines = []
for line in lines:
    # 匹配：行首（可含空格）+ "import Valid." + 非空白字符
    if re.match(r'^\s*import\s+Valid\.', line):
        # 替换第一个 "Valid." 为 "BFSProverV2.Valid."
        new_line = re.sub(r'import\s+Valid\.', 'import BFSProverV2.Valid.', line, count=1)
        new_lines.append(new_line)
    else:
        new_lines.append(line)

# 写回文件
with open(file_path, 'w', encoding='utf-8') as f:
    f.writelines(new_lines)

print(f"✅ 成功更新 Lean 文件: {file_path}")
print(f"💾 原文件已备份为: {backup_path}")